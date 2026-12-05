module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Multiple Antennas", arXiv:2303.04321 (v1),
   https://arxiv.org/abs/2303.04321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04321.ProportionalCombining

/-!
# Equal Gain Combining, Maximum Ratio Combining & Combining Gain Hierarchy
(`arXiv:2303.04321v1`, Section IV)

Closed-form achievable high-SNR mutual informations for equal gain combining (`EGC`, `Corollary
1`, eq. `(22)`) and maximum ratio combining (`MRC`, `Corollary 2`, eq. `(23)`), together with
the harmonic–arithmetic–quadratic mean
hierarchy `\mathcal{I}_{\mathrm{EGC}} \le \mathcal{I}_{\mathrm{MRC}} \le \mathcal{I}_{\max}`
(`\eqref{equ:MIequ}`, eq. `(24)`) and its exact equality characterization.

## Main declarations

- `Papers.arxiv_2303_04321.egcApproxMI`, `Papers.arxiv_2303_04321.mrcApproxMI`:
  Closed-form EGC (`\eqref{equ:MIoptegc}`) and MRC (`\eqref{equ:MIoptmrc}`) high-SNR mutual
  informations.
- `Papers.arxiv_2303_04321.corollary1_egc_mi`,
  `Papers.arxiv_2303_04321.corollary1_egc_mi_opt`,
  `Papers.arxiv_2303_04321.corollary1_egc_mi_opt_iff`,
  `Papers.arxiv_2303_04321.corollary1_egc_mi_tendsto_of_le`,
  `Papers.arxiv_2303_04321.corollary2_mrc_mi`,
  `Papers.arxiv_2303_04321.corollary2_mrc_mi_opt`,
  `Papers.arxiv_2303_04321.corollary2_mrc_mi_opt_iff`,
  `Papers.arxiv_2303_04321.corollary2_mrc_mi_tendsto_of_le`:
  Corollaries 1–2 (`\label{corollary:coro1}`, eqs. `(22)–(23)`),
  heterogeneous-splitting optimality over `\boldsymbol{\rho} \in (0, 1)^K`, uniqueness, and
  boundary attainment.
- `Papers.arxiv_2303_04321.combining_gain_hierarchy`,
  `Papers.arxiv_2303_04321.combining_gain_hierarchy_eq_iff`,
  `Papers.arxiv_2303_04321.egc_le_mrc_le_opt_mi`,
  `Papers.arxiv_2303_04321.egc_mrc_opt_mi_eq_iff`:
  Mean-value inequality `(24)` (`\eqref{equ:MIequ}`), MI ordering
  `\mathcal{I}_{\mathrm{EGC}} \le \mathcal{I}_{\mathrm{MRC}} \le \mathcal{I}_{\max}`, and
  equality characterization (`|\tilde{h}_1| = \dots = |\tilde{h}_K|`).

## Source correspondence

- **Section IV (`journal_wanchun.tex:351–394`)**: `Remark 1`, `Corollary 1`
  (`\label{corollary:coro1}`, eq. `(22)`), `Corollary 2` (`\label{corollary:coro2}`, eq. `(23)`),
  and combining gain hierarchy `\label{equ:MIequ}` (24).
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_2303_04321

/-- Achievable high-SNR mutual information `\mathcal{I}_{\mathrm{EGC}}` under equal gain
combining (`Corollary 1`, `\eqref{equ:MIoptegc}`, eq. (22)). -/
noncomputable def egcApproxMI {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) : ℝ :=
  Real.logb 2 (P * (K : ℝ) ^ 2 / ∑ k : Fin K, 1 / hAbs k ^ 2) -
    (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec))

theorem egcApproxMI_def {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) :
    egcApproxMI P σ_A σ_cov σ_rec hAbs =
      Real.logb 2 (P * (K : ℝ) ^ 2 / ∑ k : Fin K, 1 / hAbs k ^ 2) -
        (1 / 2 : ℝ) *
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) := by
  unfold egcApproxMI; rfl

/-- Achievable high-SNR mutual information `\mathcal{I}_{\mathrm{MRC}}` under maximum ratio
combining (`Corollary 2`, `\eqref{equ:MIoptmrc}`, eq. (23)). -/
noncomputable def mrcApproxMI {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) : ℝ :=
  Real.logb 2 (P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ)) -
    (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec))

theorem mrcApproxMI_def {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) :
    mrcApproxMI P σ_A σ_cov σ_rec hAbs =
      Real.logb 2 (P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ)) -
        (1 / 2 : ℝ) *
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) := by
  unfold mrcApproxMI; rfl

private lemma egc_target_eq {K : ℕ} {P σ_A σ_cov σ_rec c_β : ℝ} {hAbs : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hh : ∀ k, 0 < hAbs k) (hcβ : 0 < c_β) :
    Real.logb 2 P -
        (1 / 2 : ℝ) *
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) +
        gCombiningGain hAbs (fun _ ↦ c_β) =
      egcApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let k₀ : Fin K := ⟨0, hK⟩
  set Sinv : ℝ := ∑ k : Fin K, 1 / hAbs k ^ 2
  have hSinv_pos : 0 < Sinv :=
    lt_of_lt_of_le (one_div_pos.mpr (sq_pos_of_pos (hh k₀)))
      (Finset.single_le_sum (fun k _ ↦ one_div_nonneg.mpr (sq_nonneg (hAbs k)))
        (Finset.mem_univ k₀))
  have hnum : ∑ k : Fin K, c_β ^ 2 / hAbs k ^ 2 = c_β ^ 2 * Sinv := by
    dsimp only [Sinv]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hg : gCombiningGain hAbs (fun _ : Fin K ↦ c_β) =
      Real.logb 2 ((K : ℝ) ^ 2 / Sinv) := by
    rw [gCombiningGain_def]
    have hsum : ∑ _k : Fin K, c_β = (K : ℝ) * c_β := by simp [nsmul_eq_mul]
    rw [hnum, hsum, Real.logb_mul (sq_pos_of_pos hcβ).ne' hSinv_pos.ne',
      Real.logb_mul hK_pos.ne' hcβ.ne', Real.logb_div (sq_pos_of_pos hK_pos).ne' hSinv_pos.ne',
      sq c_β, Real.logb_mul hcβ.ne' hcβ.ne', sq (K : ℝ), Real.logb_mul hK_pos.ne' hK_pos.ne']
    ring
  rw [hg, egcApproxMI_def]
  dsimp only [Sinv]
  rw [mul_div_assoc, Real.logb_mul hP.ne' (div_pos (sq_pos_of_pos hK_pos) hSinv_pos).ne']
  ring

private lemma mrc_target_eq {K : ℕ} {P σ_A σ_cov σ_rec c_β : ℝ} {hAbs : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hh : ∀ k, 0 < hAbs k) (hcβ : 0 < c_β) :
    Real.logb 2 P -
        (1 / 2 : ℝ) *
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) +
        gCombiningGain hAbs (fun k ↦ c_β * hAbs k) =
      mrcApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let k₀ : Fin K := ⟨0, hK⟩
  have hSh_pos : 0 < ∑ k : Fin K, hAbs k :=
    lt_of_lt_of_le (hh k₀) (Finset.single_le_sum (fun k _ ↦ (hh k).le) (Finset.mem_univ k₀))
  have hnum : ∑ k : Fin K, (c_β * hAbs k) ^ 2 / hAbs k ^ 2 = (K : ℝ) * c_β ^ 2 := by
    calc
      ∑ k : Fin K, (c_β * hAbs k) ^ 2 / hAbs k ^ 2 = ∑ _k : Fin K, c_β ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [(hh k).ne']
      _ = (K : ℝ) * c_β ^ 2 := by simp [nsmul_eq_mul]
  have hg : gCombiningGain hAbs (fun k ↦ c_β * hAbs k) =
      Real.logb 2 ((∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ)) := by
    rw [gCombiningGain_def]
    have hsum : ∑ k : Fin K, c_β * hAbs k = c_β * ∑ k : Fin K, hAbs k := by rw [← Finset.mul_sum]
    rw [hnum, hsum, Real.logb_mul hK_pos.ne' (sq_pos_of_pos hcβ).ne',
      Real.logb_mul hcβ.ne' hSh_pos.ne',
      Real.logb_div (sq_pos_of_pos hSh_pos).ne' hK_pos.ne',
      sq c_β, Real.logb_mul hcβ.ne' hcβ.ne',
      sq (∑ k : Fin K, hAbs k), Real.logb_mul hSh_pos.ne' hSh_pos.ne']
    ring
  rw [hg, mrcApproxMI_def, mul_div_assoc,
    Real.logb_mul hP.ne' (div_pos (sq_pos_of_pos hSh_pos) hK_pos).ne']
  ring

private lemma corollary1_egc_mi_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec)
        (fun _ ↦ c_α) (fun _ ↦ c_β) =
      egcApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hB : 0 < sumBeta (fun _ : Fin K ↦ c_β * (1 : ℝ)) := by
    rw [sumBeta_def]; simpa using mul_pos hK_pos hcβ
  let k₀ : Fin K := ⟨0, hK⟩
  have hSinv_pos : 0 < ∑ k : Fin K, 1 / hAbs k ^ 2 :=
    lt_of_lt_of_le (one_div_pos.mpr (sq_pos_of_pos (hh k₀)))
      (Finset.single_le_sum (fun k _ ↦ one_div_nonneg.mpr (sq_nonneg (hAbs k)))
        (Finset.mem_univ k₀))
  have hnum : ∑ k : Fin K, (c_β * (1 : ℝ)) ^ 2 / hAbs k ^ 2 =
      c_β ^ 2 * ∑ k : Fin K, 1 / hAbs k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hW : 0 < ∑ k : Fin K, (c_β * (1 : ℝ)) ^ 2 / hAbs k ^ 2 := by rw [hnum]; positivity
  have hegc := remark2_proportional_combining_mi (w := fun _ : Fin K ↦ (1 : ℝ))
    hP hA hcov hrec hcond hh hcα hcβ.ne' hB hW
  simp only [mul_one] at hegc
  rw [hegc]
  exact egc_target_eq (P := P) (σ_A := σ_A) (σ_cov := σ_cov) (σ_rec := σ_rec) hK hP hh hcβ

/-- **Corollary 1 (`\label{corollary:coro1}`, `\eqref{equ:MIoptegc}`, eq. (22))**:
under equal gain combining (`\alpha_k = c_\alpha`, `\beta_k = c_\beta` with
`c_\alpha, c_\beta \ne 0`), the high-SNR mutual information equals `\mathcal{I}_{\mathrm{EGC}}`. -/
theorem corollary1_egc_mi {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ} {hAbs : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec)
        (fun _ ↦ c_α) (fun _ ↦ c_β) =
      egcApproxMI P σ_A σ_cov σ_rec hAbs := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun _ : Fin K ↦ c_β) = fun _ : Fin K ↦ -(-c_β) := by ext; ring
    rw [hneg, approxMI_neg_beta]
    exact corollary1_egc_mi_pos hK hP hA hcov hrec hcond hh hcα (neg_pos.mpr hcβ_neg)
  · exact corollary1_egc_mi_pos hK hP hA hcov hrec hcond hh hcα hcβ_pos

private lemma corollary1_egc_mi_opt_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs ρ : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun _ ↦ c_α) (fun _ ↦ c_β) ≤
      egcApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hB : 0 < sumBeta (fun _ : Fin K ↦ c_β * (1 : ℝ)) := by
    rw [sumBeta_def]; simpa using mul_pos hK_pos hcβ
  have hle := remark2_proportional_combining_opt (w := fun _ : Fin K ↦ (1 : ℝ))
    hP hA hcov hrec hρ0 hρ1 hh hcα hcβ.ne' hB
  simp only [mul_one] at hle
  rw [egc_target_eq hK hP hh hcβ] at hle
  exact hle

/-- **Corollary 1 (Global Splitting Optimality Under EGC,
`\eqref{equ:MIoptegc}`)**: for any heterogeneous splitting vector `\boldsymbol{\rho} \in (0, 1)^K`
under equal gain combining, `approxMI` is bounded above by `\mathcal{I}_{\mathrm{EGC}}`. -/
theorem corollary1_egc_mi_opt {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ} {hAbs ρ : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun _ ↦ c_α) (fun _ ↦ c_β) ≤
      egcApproxMI P σ_A σ_cov σ_rec hAbs := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun _ : Fin K ↦ c_β) = fun _ : Fin K ↦ -(-c_β) := by ext; ring
    rw [hneg, approxMI_neg_beta]
    exact corollary1_egc_mi_opt_pos hK hP hA hcov hrec hρ0 hρ1 hh hcα (neg_pos.mpr hcβ_neg)
  · exact corollary1_egc_mi_opt_pos hK hP hA hcov hrec hρ0 hρ1 hh hcα hcβ_pos

private lemma corollary1_egc_mi_opt_iff_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs ρ : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : ∀ k, 0 < ρ k)
    (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun _ ↦ c_α) (fun _ ↦ c_β) =
        egcApproxMI P σ_A σ_cov σ_rec hAbs ↔
      ∀ k, ρ k = optSplittingRatio σ_A σ_cov σ_rec := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hB : 0 < sumBeta (fun _ : Fin K ↦ c_β * (1 : ℝ)) := by
    rw [sumBeta_def]; simpa using mul_pos hK_pos hcβ
  have hiff := remark2_proportional_combining_opt_iff (w := fun _ : Fin K ↦ (1 : ℝ)) (ρ := ρ)
    hP hA hcov hrec hcond hρ0 hρ1 hh hcα hcβ.ne' (fun _ ↦ one_ne_zero) hB
  simp only [mul_one] at hiff
  rwa [← egc_target_eq hK hP hh hcβ]

/-- **Corollary 1 (Uniqueness of Optimal Splitting Under EGC,
`\eqref{equ:MIoptegc}`)**: in the splitting regime
`\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, EGC achieves `\mathcal{I}_{\mathrm{EGC}}` iff
`\rho_k = \rho^* = \Upsilon` for every antenna `k`. -/
theorem corollary1_egc_mi_opt_iff {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ} {hAbs ρ : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun _ ↦ c_α) (fun _ ↦ c_β) =
        egcApproxMI P σ_A σ_cov σ_rec hAbs ↔
      ∀ k, ρ k = optSplittingRatio σ_A σ_cov σ_rec := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun _ : Fin K ↦ c_β) = fun _ : Fin K ↦ -(-c_β) := by ext; ring
    rw [hneg, approxMI_neg_beta]
    exact corollary1_egc_mi_opt_iff_pos hK hP hA hcov hrec hcond hρ0 hρ1 hh hcα
      (neg_pos.mpr hcβ_neg)
  · exact corollary1_egc_mi_opt_iff_pos hK hP hA hcov hrec hcond hρ0 hρ1 hh hcα hcβ_pos

private lemma corollary1_egc_mi_tendsto_of_le_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    Tendsto
      (fun ρ : ℝ ↦ approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun _ ↦ c_α) (fun _ ↦ c_β))
      (𝓝[<] 1) (nhds (egcApproxMI P σ_A σ_cov σ_rec hAbs)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hB : 0 < sumBeta (fun _ : Fin K ↦ c_β * (1 : ℝ)) := by
    rw [sumBeta_def]; simpa using mul_pos hK_pos hcβ
  have ht := remark2_proportional_combining_tendsto_of_le (w := fun _ : Fin K ↦ (1 : ℝ))
    hP hA hcov hrec hcond hh hcα hcβ.ne' hB
  simp only [mul_one] at ht
  rwa [← egc_target_eq hK hP hh hcβ]

/-- **Corollary 1 (Boundary Attainment Under EGC,
`\eqref{equ:MIoptegc}`)**: when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`
(`\rho^* = 1`), the EGC mutual information converges as `\rho \to 1^-` to
`\mathcal{I}_{\mathrm{EGC}}`. -/
theorem corollary1_egc_mi_tendsto_of_le {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    Tendsto
      (fun ρ : ℝ ↦ approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun _ ↦ c_α) (fun _ ↦ c_β))
      (𝓝[<] 1) (nhds (egcApproxMI P σ_A σ_cov σ_rec hAbs)) := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun _ : Fin K ↦ c_β) = fun _ : Fin K ↦ -(-c_β) := by ext; ring
    have hfun :
        (fun ρ : ℝ ↦
            approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun _ ↦ c_α) (fun _ ↦ c_β)) =
          fun ρ : ℝ ↦
            approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun _ ↦ c_α) (fun _ ↦ -c_β) :=
      funext fun ρ ↦ by rw [hneg, approxMI_neg_beta]
    rw [hfun]
    exact corollary1_egc_mi_tendsto_of_le_pos hK hP hA hcov hrec hcond hh hcα
      (neg_pos.mpr hcβ_neg)
  · exact corollary1_egc_mi_tendsto_of_le_pos hK hP hA hcov hrec hcond hh hcα hcβ_pos

private lemma mrc_sumBeta_pos {K : ℕ} {c_β : ℝ} {hAbs : Fin K → ℝ}
    (hK : 0 < K) (hh : ∀ k, 0 < hAbs k) (hcβ : 0 < c_β) :
    0 < sumBeta (fun k ↦ c_β * hAbs k) := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hSh_pos : 0 < ∑ k : Fin K, hAbs k :=
    lt_of_lt_of_le (hh k₀) (Finset.single_le_sum (fun k _ ↦ (hh k).le) (Finset.mem_univ k₀))
  rw [sumBeta_def, ← Finset.mul_sum]
  exact mul_pos hcβ hSh_pos

private lemma corollary2_mrc_mi_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec)
        (fun k ↦ c_α * hAbs k) (fun k ↦ c_β * hAbs k) =
      mrcApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hB := mrc_sumBeta_pos hK hh hcβ
  have hnum : ∑ k : Fin K, (c_β * hAbs k) ^ 2 / hAbs k ^ 2 = (K : ℝ) * c_β ^ 2 := by
    calc
      ∑ k : Fin K, (c_β * hAbs k) ^ 2 / hAbs k ^ 2 = ∑ _k : Fin K, c_β ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [(hh k).ne']
      _ = (K : ℝ) * c_β ^ 2 := by simp [nsmul_eq_mul]
  have hW : 0 < ∑ k : Fin K, (c_β * hAbs k) ^ 2 / hAbs k ^ 2 := by rw [hnum]; positivity
  rw [remark2_proportional_combining_mi hP hA hcov hrec hcond hh hcα hcβ.ne' hB hW]
  exact mrc_target_eq hK hP hh hcβ

/-- **Corollary 2 (`\label{corollary:coro2}`, `\eqref{equ:MIoptmrc}`, eq. (23))**:
under maximum ratio combining (`\alpha_k = c_\alpha |\tilde{h}_k|`,
`\beta_k = c_\beta |\tilde{h}_k|` with `c_\alpha, c_\beta \ne 0`), the high-SNR mutual
information equals `\mathcal{I}_{\mathrm{MRC}}`. -/
theorem corollary2_mrc_mi {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ} {hAbs : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec)
        (fun k ↦ c_α * hAbs k) (fun k ↦ c_β * hAbs k) =
      mrcApproxMI P σ_A σ_cov σ_rec hAbs := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun k ↦ c_β * hAbs k) = fun k ↦ -((-c_β) * hAbs k) := by ext k; ring
    rw [hneg, approxMI_neg_beta]
    exact corollary2_mrc_mi_pos hK hP hA hcov hrec hcond hh hcα (neg_pos.mpr hcβ_neg)
  · exact corollary2_mrc_mi_pos hK hP hA hcov hrec hcond hh hcα hcβ_pos

private lemma corollary2_mrc_mi_opt_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs ρ : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * hAbs k) (fun k ↦ c_β * hAbs k) ≤
      mrcApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hB := mrc_sumBeta_pos hK hh hcβ
  have hle := remark2_proportional_combining_opt hP hA hcov hrec hρ0 hρ1 hh hcα hcβ.ne' hB
  rwa [mrc_target_eq hK hP hh hcβ] at hle

/-- **Corollary 2 (Global Splitting Optimality Under MRC,
`\eqref{equ:MIoptmrc}`)**: for any heterogeneous splitting vector `\boldsymbol{\rho} \in (0, 1)^K`
under maximum ratio combining, `approxMI` is bounded above by `\mathcal{I}_{\mathrm{MRC}}`. -/
theorem corollary2_mrc_mi_opt {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ} {hAbs ρ : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * hAbs k) (fun k ↦ c_β * hAbs k) ≤
      mrcApproxMI P σ_A σ_cov σ_rec hAbs := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun k ↦ c_β * hAbs k) = fun k ↦ -((-c_β) * hAbs k) := by ext k; ring
    rw [hneg, approxMI_neg_beta]
    exact corollary2_mrc_mi_opt_pos hK hP hA hcov hrec hρ0 hρ1 hh hcα (neg_pos.mpr hcβ_neg)
  · exact corollary2_mrc_mi_opt_pos hK hP hA hcov hrec hρ0 hρ1 hh hcα hcβ_pos

private lemma corollary2_mrc_mi_opt_iff_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs ρ : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : ∀ k, 0 < ρ k)
    (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * hAbs k) (fun k ↦ c_β * hAbs k) =
        mrcApproxMI P σ_A σ_cov σ_rec hAbs ↔
      ∀ k, ρ k = optSplittingRatio σ_A σ_cov σ_rec := by
  have hB := mrc_sumBeta_pos hK hh hcβ
  have hiff := remark2_proportional_combining_opt_iff hP hA hcov hrec hcond hρ0 hρ1 hh hcα hcβ.ne'
    (fun k ↦ (hh k).ne') hB
  rwa [← mrc_target_eq hK hP hh hcβ]

/-- **Corollary 2 (Uniqueness of Optimal Splitting Under MRC,
`\eqref{equ:MIoptmrc}`)**: in the splitting regime
`\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, MRC achieves `\mathcal{I}_{\mathrm{MRC}}` iff
`\rho_k = \rho^* = \Upsilon` for every antenna `k`. -/
theorem corollary2_mrc_mi_opt_iff {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ} {hAbs ρ : Fin K → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ (fun k ↦ c_α * hAbs k) (fun k ↦ c_β * hAbs k) =
        mrcApproxMI P σ_A σ_cov σ_rec hAbs ↔
      ∀ k, ρ k = optSplittingRatio σ_A σ_cov σ_rec := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun k ↦ c_β * hAbs k) = fun k ↦ -((-c_β) * hAbs k) := by ext k; ring
    rw [hneg, approxMI_neg_beta]
    exact corollary2_mrc_mi_opt_iff_pos hK hP hA hcov hrec hcond hρ0 hρ1 hh hcα
      (neg_pos.mpr hcβ_neg)
  · exact corollary2_mrc_mi_opt_iff_pos hK hP hA hcov hrec hcond hρ0 hρ1 hh hcα hcβ_pos

private lemma corollary2_mrc_mi_tendsto_of_le_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    Tendsto
      (fun ρ : ℝ ↦
        approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ c_α * hAbs k)
          (fun k ↦ c_β * hAbs k))
      (𝓝[<] 1) (nhds (mrcApproxMI P σ_A σ_cov σ_rec hAbs)) := by
  have hB := mrc_sumBeta_pos hK hh hcβ
  have ht := remark2_proportional_combining_tendsto_of_le hP hA hcov hrec hcond hh hcα hcβ.ne' hB
  rwa [← mrc_target_eq hK hP hh hcβ]

/-- **Corollary 2 (Boundary Attainment Under MRC,
`\eqref{equ:MIoptmrc}`)**: when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`
(`\rho^* = 1`), the MRC mutual information converges as `\rho \to 1^-` to
`\mathcal{I}_{\mathrm{MRC}}`. -/
theorem corollary2_mrc_mi_tendsto_of_le {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hK : 0 < K) (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    Tendsto
      (fun ρ : ℝ ↦
        approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ c_α * hAbs k)
          (fun k ↦ c_β * hAbs k))
      (𝓝[<] 1) (nhds (mrcApproxMI P σ_A σ_cov σ_rec hAbs)) := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun k ↦ c_β * hAbs k) = fun k ↦ -((-c_β) * hAbs k) := by ext k; ring
    simp_rw [hneg, approxMI_neg_beta]
    exact corollary2_mrc_mi_tendsto_of_le_pos hK hP hA hcov hrec hcond hh hcα
      (neg_pos.mpr hcβ_neg)
  · exact corollary2_mrc_mi_tendsto_of_le_pos hK hP hA hcov hrec hcond hh hcα hcβ_pos

private lemma lagrange_sum_sq_eq_iff {K : ℕ} (a b : Fin K → ℝ) :
    (∑ i : Fin K, a i ^ 2) * (∑ j : Fin K, b j ^ 2) = (∑ i : Fin K, a i * b i) ^ 2 ↔
      ∀ i j : Fin K, a i * b j = a j * b i := by
  have hid :
      ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i : Fin K, a i ^ 2) * (∑ j : Fin K, b j ^ 2) -
          (∑ i : Fin K, a i * b i) ^ 2) := by
    have hexp :
        ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 =
          ∑ i : Fin K,
            (a i ^ 2 * ∑ j : Fin K, b j ^ 2 - 2 * (a i * b i) * ∑ j : Fin K, a j * b j +
              b i ^ 2 * ∑ j : Fin K, a j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ∑ j : Fin K, (a i * b j - a j * b i) ^ 2
          = ∑ j : Fin K,
              (a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = a i ^ 2 * ∑ j : Fin K, b j ^ 2 - 2 * (a i * b i) * ∑ j : Fin K, a j * b j +
              b i ^ 2 * ∑ j : Fin K, a j ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  constructor
  · intro heq
    have hzero : ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 = 0 := by linarith [hid]
    have h1 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (a i * b j - a j * b i)).mp hzero
    intro i j
    have h2 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a i * b j - a j * b i)).mp
        (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro hall
    have hzero : ∑ i : Fin K, ∑ j : Fin K, (a i * b j - a j * b i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hall i j, sub_self, sq, mul_zero]
    linarith [hid]

/-- **Harmonic–Arithmetic–Quadratic Mean Inequality (`\eqref{equ:MIequ}`, eq. (24))**:
`\frac{K^2}{\sum_{k=1}^K \frac{1}{|\tilde{h}_k|^2}} \le
\frac{(\sum_{k=1}^K |\tilde{h}_k|)^2}{K} \le \sum_{k=1}^K |\tilde{h}_k|^2`. -/
theorem combining_gain_hierarchy {K : ℕ} (hK : 0 < K) {hAbs : Fin K → ℝ} (hh : ∀ k, 0 < hAbs k) :
    (K : ℝ) ^ 2 / (∑ k : Fin K, 1 / hAbs k ^ 2) ≤ (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) ∧
      (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) ≤ ∑ k : Fin K, hAbs k ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let k₀ : Fin K := ⟨0, hK⟩
  have hSinv_pos : 0 < ∑ k : Fin K, 1 / hAbs k ^ 2 :=
    lt_of_lt_of_le (one_div_pos.mpr (sq_pos_of_pos (hh k₀)))
      (Finset.single_le_sum (fun k _ ↦ one_div_nonneg.mpr (sq_nonneg (hAbs k)))
        (Finset.mem_univ k₀))
  refine ⟨?_, ?_⟩
  · have hcs1 :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
        (fun k ↦ Real.sqrt (hAbs k)) (fun k ↦ 1 / Real.sqrt (hAbs k))
    have hid1 : ∑ k : Fin K, Real.sqrt (hAbs k) * (1 / Real.sqrt (hAbs k)) = (K : ℝ) := by
      calc
        ∑ k : Fin K, Real.sqrt (hAbs k) * (1 / Real.sqrt (hAbs k)) = ∑ _k : Fin K, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [(Real.sqrt_pos.mpr (hh k)).ne']
        _ = (K : ℝ) := by simp
    have hsq1a : ∑ k : Fin K, Real.sqrt (hAbs k) ^ 2 = ∑ k : Fin K, hAbs k := by
      refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hh k).le
    have hsq1b : ∑ k : Fin K, (1 / Real.sqrt (hAbs k)) ^ 2 = ∑ k : Fin K, 1 / hAbs k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_div_pow, Real.sq_sqrt (hh k).le]
    rw [hid1, hsq1a, hsq1b] at hcs1
    have hcs2 :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
        (fun _ : Fin K ↦ (1 : ℝ)) (fun k ↦ 1 / hAbs k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs2
    have hsq2 : ∑ k : Fin K, (1 / hAbs k) ^ 2 = ∑ k : Fin K, 1 / hAbs k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsq2] at hcs2
    have hSh_nonneg : 0 ≤ ∑ k : Fin K, hAbs k := Finset.sum_nonneg fun k _ ↦ (hh k).le
    have hS1_nonneg : 0 ≤ ∑ k : Fin K, 1 / hAbs k :=
      Finset.sum_nonneg fun k _ ↦ one_div_nonneg.mpr (hh k).le
    have hK4 : (K : ℝ) ^ 4 ≤ (∑ k : Fin K, hAbs k) ^ 2 * (∑ k : Fin K, 1 / hAbs k) ^ 2 := by
      calc
        (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ k : Fin K, hAbs k) * (∑ k : Fin K, 1 / hAbs k)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcs1 2
        _ = (∑ k : Fin K, hAbs k) ^ 2 * (∑ k : Fin K, 1 / hAbs k) ^ 2 := mul_pow _ _ 2
    have hK4' :
        (K : ℝ) ^ 4 ≤ (∑ k : Fin K, hAbs k) ^ 2 * ((K : ℝ) * ∑ k : Fin K, 1 / hAbs k ^ 2) :=
      le_trans hK4 (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
    rw [div_le_div_iff₀ hSinv_pos hK_pos]
    nlinarith [sq_pos_of_pos hK_pos]
  · have hcs :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) hAbs (fun _ : Fin K ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    rw [div_le_iff₀ hK_pos]
    linarith

/-- **Equality characterization for `(24)` (`Section IV`, `journal_wanchun.tex:393`)**:
either inequality in `combining_gain_hierarchy` holds with equality if and only if
`|\tilde{h}_1| = |\tilde{h}_2| = \dots = |\tilde{h}_K|`. -/
theorem combining_gain_hierarchy_eq_iff {K : ℕ} (hK : 0 < K) {hAbs : Fin K → ℝ}
    (hh : ∀ k, 0 < hAbs k) :
    ((K : ℝ) ^ 2 / (∑ k : Fin K, 1 / hAbs k ^ 2) = (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) ↔
        ∀ i j : Fin K, hAbs i = hAbs j) ∧
      ((∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) = ∑ k : Fin K, hAbs k ^ 2 ↔
        ∀ i j : Fin K, hAbs i = hAbs j) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let k₀ : Fin K := ⟨0, hK⟩
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  have hSinv_pos : 0 < ∑ k : Fin K, 1 / hAbs k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (sq_pos_of_pos (hh k))) hne
  have hSh_pos : 0 < ∑ k : Fin K, hAbs k := Finset.sum_pos (fun k _ ↦ hh k) hne
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro heq
    have hcs1 :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
        (fun k ↦ Real.sqrt (hAbs k)) (fun k ↦ 1 / Real.sqrt (hAbs k))
    have hid1 : ∑ k : Fin K, Real.sqrt (hAbs k) * (1 / Real.sqrt (hAbs k)) = (K : ℝ) := by
      calc
        ∑ k : Fin K, Real.sqrt (hAbs k) * (1 / Real.sqrt (hAbs k)) = ∑ _k : Fin K, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [(Real.sqrt_pos.mpr (hh k)).ne']
        _ = (K : ℝ) := by simp
    have hsq1a : ∑ k : Fin K, Real.sqrt (hAbs k) ^ 2 = ∑ k : Fin K, hAbs k :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hh k).le
    have hsq1b : ∑ k : Fin K, (1 / Real.sqrt (hAbs k)) ^ 2 = ∑ k : Fin K, 1 / hAbs k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_div_pow, Real.sq_sqrt (hh k).le]
    rw [hid1, hsq1a, hsq1b] at hcs1
    have hcs2 :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
        (fun _ : Fin K ↦ (1 : ℝ)) (fun k ↦ 1 / hAbs k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs2
    have hsq2 : ∑ k : Fin K, (1 / hAbs k) ^ 2 = ∑ k : Fin K, 1 / hAbs k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsq2] at hcs2
    have hSh_nonneg : 0 ≤ ∑ k : Fin K, hAbs k := Finset.sum_nonneg fun k _ ↦ (hh k).le
    have hS1_nonneg : 0 ≤ ∑ k : Fin K, 1 / hAbs k :=
      Finset.sum_nonneg fun k _ ↦ one_div_nonneg.mpr (hh k).le
    have hK4 : (K : ℝ) ^ 4 ≤ (∑ k : Fin K, hAbs k) ^ 2 * (∑ k : Fin K, 1 / hAbs k) ^ 2 := by
      calc
        (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ k : Fin K, hAbs k) * (∑ k : Fin K, 1 / hAbs k)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcs1 2
        _ = (∑ k : Fin K, hAbs k) ^ 2 * (∑ k : Fin K, 1 / hAbs k) ^ 2 := mul_pow _ _ 2
    rw [div_eq_div_iff hSinv_pos.ne' hK_pos.ne'] at heq
    have hK4_eq :
        (K : ℝ) ^ 4 = (∑ k : Fin K, hAbs k) ^ 2 * ((K : ℝ) * ∑ k : Fin K, 1 / hAbs k ^ 2) := by
      nlinarith [sq_pos_of_pos hK_pos]
    have hcs2_eq : (∑ k : Fin K, (1 : ℝ) ^ 2) * (∑ k : Fin K, (1 / hAbs k) ^ 2) =
        (∑ k : Fin K, (1 : ℝ) * (1 / hAbs k)) ^ 2 := by
      simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsq2]
      nlinarith [sq_pos_of_pos hSh_pos]
    have hinv := (lagrange_sum_sq_eq_iff (fun _ : Fin K ↦ (1 : ℝ)) (fun k ↦ 1 / hAbs k)).mp hcs2_eq
    intro i j
    have hij := hinv i j
    simp only [one_mul] at hij
    exact inv_injective (by simpa [one_div] using hij.symm)
  · intro hall
    have hk_eq : ∀ k : Fin K, hAbs k = hAbs k₀ := fun k ↦ hall k k₀
    have hSinv : ∑ k : Fin K, 1 / hAbs k ^ 2 = (K : ℝ) * (1 / hAbs k₀ ^ 2) := by
      calc
        ∑ k : Fin K, 1 / hAbs k ^ 2 = ∑ _k : Fin K, 1 / hAbs k₀ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hk_eq k]
        _ = (K : ℝ) * (1 / hAbs k₀ ^ 2) := by simp [nsmul_eq_mul]
    have hSh : ∑ k : Fin K, hAbs k = (K : ℝ) * hAbs k₀ := by
      calc
        ∑ k : Fin K, hAbs k = ∑ _k : Fin K, hAbs k₀ := Finset.sum_congr rfl fun k _ ↦ hk_eq k
        _ = (K : ℝ) * hAbs k₀ := by simp [nsmul_eq_mul]
    rw [hSinv, hSh]
    field_simp [hK_pos.ne', (hh k₀).ne']
  · intro heq
    have hcs_eq :
        (∑ k : Fin K, hAbs k ^ 2) * (∑ _k : Fin K, (1 : ℝ) ^ 2) =
          (∑ k : Fin K, hAbs k * (1 : ℝ)) ^ 2 := by
      simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact ((div_eq_iff hK_pos.ne').mp heq).symm
    have hprop := (lagrange_sum_sq_eq_iff hAbs (fun _ : Fin K ↦ (1 : ℝ))).mp hcs_eq
    intro i j
    simpa only [mul_one] using hprop i j
  · intro hall
    have hk_eq : ∀ k : Fin K, hAbs k = hAbs k₀ := fun k ↦ hall k k₀
    have hSh : ∑ k : Fin K, hAbs k = (K : ℝ) * hAbs k₀ := by
      calc
        ∑ k : Fin K, hAbs k = ∑ _k : Fin K, hAbs k₀ := Finset.sum_congr rfl fun k _ ↦ hk_eq k
        _ = (K : ℝ) * hAbs k₀ := by simp [nsmul_eq_mul]
    have hH : ∑ k : Fin K, hAbs k ^ 2 = (K : ℝ) * hAbs k₀ ^ 2 := by
      calc
        ∑ k : Fin K, hAbs k ^ 2 = ∑ _k : Fin K, hAbs k₀ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hk_eq k]
        _ = (K : ℝ) * hAbs k₀ ^ 2 := by simp [nsmul_eq_mul]
    rw [hSh, hH]
    field_simp [hK_pos.ne']

/-- **Mutual information combining hierarchy (`Section IV`, `journal_wanchun.tex:387–393`)**:
`\mathcal{I}_{\mathrm{EGC}} \le \mathcal{I}_{\mathrm{MRC}} \le \mathcal{I}_{\max}`. -/
theorem egc_le_mrc_le_opt_mi {K : ℕ} (hK : 0 < K) {P σ_A σ_cov σ_rec : ℝ} {hAbs : Fin K → ℝ}
    (hP : 0 < P) (hh : ∀ k, 0 < hAbs k) :
    egcApproxMI P σ_A σ_cov σ_rec hAbs ≤ mrcApproxMI P σ_A σ_cov σ_rec hAbs ∧
      mrcApproxMI P σ_A σ_cov σ_rec hAbs ≤ maxApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hSinv_pos : 0 < ∑ k : Fin K, 1 / hAbs k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (sq_pos_of_pos (hh k))) hne
  have hSh_pos : 0 < ∑ k : Fin K, hAbs k := Finset.sum_pos (fun k _ ↦ hh k) hne
  have hH_pos : 0 < ∑ k : Fin K, hAbs k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hh k)) hne
  obtain ⟨h1, h2⟩ := combining_gain_hierarchy hK hh
  unfold egcApproxMI mrcApproxMI
  rw [maxApproxMI_def, ← Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · have hpos1 : 0 < P * (K : ℝ) ^ 2 / ∑ k : Fin K, 1 / hAbs k ^ 2 := by positivity
    have hpos2 : 0 < P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) := by positivity
    have hle1 : P * (K : ℝ) ^ 2 / ∑ k : Fin K, 1 / hAbs k ^ 2 ≤
        P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h1 hP.le
    linarith [(Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos1 hpos2).mpr hle1]
  · have hpos2 : 0 < P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) := by positivity
    have hpos3 : 0 < P * ∑ k : Fin K, hAbs k ^ 2 := by positivity
    have hle2 : P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) ≤ P * ∑ k : Fin K, hAbs k ^ 2 := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h2 hP.le
    linarith [(Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos2 hpos3).mpr hle2]

/-- **Equality characterization for the MI combining hierarchy (`Section IV`,
`journal_wanchun.tex:393`)**:
`\mathcal{I}_{\mathrm{EGC}} = \mathcal{I}_{\mathrm{MRC}}` or
`\mathcal{I}_{\mathrm{MRC}} = \mathcal{I}_{\max}` if and only if
`|\tilde{h}_1| = |\tilde{h}_2| = \dots = |\tilde{h}_K|`. -/
theorem egc_mrc_opt_mi_eq_iff {K : ℕ} (hK : 0 < K) {P σ_A σ_cov σ_rec : ℝ} {hAbs : Fin K → ℝ}
    (hP : 0 < P) (hh : ∀ k, 0 < hAbs k) :
    (egcApproxMI P σ_A σ_cov σ_rec hAbs = mrcApproxMI P σ_A σ_cov σ_rec hAbs ↔
        ∀ i j : Fin K, hAbs i = hAbs j) ∧
      (mrcApproxMI P σ_A σ_cov σ_rec hAbs = maxApproxMI P σ_A σ_cov σ_rec hAbs ↔
        ∀ i j : Fin K, hAbs i = hAbs j) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hSinv_pos : 0 < ∑ k : Fin K, 1 / hAbs k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (sq_pos_of_pos (hh k))) hne
  have hSh_pos : 0 < ∑ k : Fin K, hAbs k := Finset.sum_pos (fun k _ ↦ hh k) hne
  have hH_pos : 0 < ∑ k : Fin K, hAbs k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hh k)) hne
  obtain ⟨heq1, heq2⟩ := combining_gain_hierarchy_eq_iff hK hh
  unfold egcApproxMI mrcApproxMI
  rw [maxApproxMI_def, ← Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · have hpos1 : 0 < P * (K : ℝ) ^ 2 / ∑ k : Fin K, 1 / hAbs k ^ 2 := by positivity
    have hpos2 : 0 < P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) := by positivity
    rw [sub_left_inj]
    refine ⟨fun hlog ↦ heq1.mp ?_, fun hall ↦ ?_⟩
    · have hval := Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) hpos1 hpos2 hlog
      simpa only [mul_div_assoc] using mul_left_cancel₀ hP.ne' (by simpa [mul_div_assoc] using hval)
    · have hval : (K : ℝ) ^ 2 / ∑ k : Fin K, 1 / hAbs k ^ 2 = (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) :=
        heq1.mpr hall
      rw [mul_div_assoc, mul_div_assoc, hval]
  · have hpos2 : 0 < P * (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) := by positivity
    have hpos3 : 0 < P * ∑ k : Fin K, hAbs k ^ 2 := by positivity
    rw [sub_left_inj]
    refine ⟨fun hlog ↦ heq2.mp ?_, fun hall ↦ ?_⟩
    · have hval := Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) hpos2 hpos3 hlog
      exact mul_left_cancel₀ hP.ne' (by simpa only [mul_div_assoc] using hval)
    · have hval : (∑ k : Fin K, hAbs k) ^ 2 / (K : ℝ) = ∑ k : Fin K, hAbs k ^ 2 := heq2.mpr hall
      rw [mul_div_assoc, hval]

end Papers.arxiv_2303_04321
