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
# Heterogeneous Splitting Reduction & Cauchy–Schwarz Bounds (`arXiv:2303.04321v1`, Appendix B)

Reduction of the high-SNR approximated mutual information `approxMI` over arbitrary heterogeneous
power splitting ratios `\boldsymbol{\rho} \in (0, 1)^K` and non-degenerate combining weights
`\boldsymbol{\alpha}, \boldsymbol{\beta}` to an effective uniform splitting ratio
`\bar{\rho} \in (0, 1)` (`Proposition 2`, Section IV & Appendix B).

## Main declarations

- `Papers.arxiv_2303_04321.heteroSx`, `Papers.arxiv_2303_04321.heteroU`,
  `Papers.arxiv_2303_04321.heteroV`, `Papers.arxiv_2303_04321.heteroEffectiveRho`,
  `Papers.arxiv_2303_04321.heteroTBar`, `Papers.arxiv_2303_04321.heteroVQ`,
  `Papers.arxiv_2303_04321.heteroVIM`:
  Normalized Cauchy–Schwarz functionals, effective uniform splitting ratio `\bar{\rho}`,
  effective amplitude bound `\bar{t}`, and tangent-plane variances `V_Q, V_{IM}`.
- `Papers.arxiv_2303_04321.hetero_U_cs_and_iff`,
  `Papers.arxiv_2303_04321.hetero_V_cs_and_iff`,
  `Papers.arxiv_2303_04321.hetero_Sx_cs_and_iff`:
  Weighted Cauchy–Schwarz bounds and exact equality characterizations.
- `Papers.arxiv_2303_04321.approxMI_le_of_noiseFactorS_bound`:
  Global upper bound `approxMI \le maxApproxMI` whenever `s(\rho^*) \le s(\bar{\rho})`.

## Source correspondence

- **Section IV (`journal_wanchun.tex:293–350`)**: Optimization problem `\label{equ:MIopti}` (16)
  and Proposition 2.
- **Appendix B (`journal_wanchun.tex:655–861`)**: Reduction from heterogeneous splitting
  vectors `\boldsymbol{\rho}` and general combining weights to uniform splitting and proportional
  channel-power weights.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_2303_04321

/-- Normalized squared CD weight sum `S_x = \sum_{k=1}^K x_k^2` where
`x_k = \alpha_k / ((\sum_j \alpha_j) |\tilde{h}_k|)`. -/
noncomputable def heteroSx {K : ℕ} (hAbs α : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) ^ 2

theorem heteroSx_def {K : ℕ} (hAbs α : Fin K → ℝ) :
    heteroSx hAbs α = ∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) ^ 2 := by
  unfold heteroSx; rfl

/-- Splitting-weighted CD variance sum `U = \sum_{k=1}^K x_k^2 / \rho_k`. -/
noncomputable def heteroU {K : ℕ} (hAbs ρ α : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) ^ 2 / ρ k

theorem heteroU_def {K : ℕ} (hAbs ρ α : Fin K → ℝ) :
    heteroU hAbs ρ α = ∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) ^ 2 / ρ k := by
  unfold heteroU; rfl

/-- Splitting-weighted ED variance sum `V = \sum_{k=1}^K y_k^2 / (1 - \rho_k)` where
`y_k = \beta_k / ((\sum_j \beta_j) |\tilde{h}_k|)`. -/
noncomputable def heteroV {K : ℕ} (hAbs ρ β : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (β k / (sumBeta β * hAbs k)) ^ 2 / (1 - ρ k)

theorem heteroV_def {K : ℕ} (hAbs ρ β : Fin K → ℝ) :
    heteroV hAbs ρ β = ∑ k : Fin K, (β k / (sumBeta β * hAbs k)) ^ 2 / (1 - ρ k) := by
  unfold heteroV; rfl

/-- Effective uniform splitting ratio `\bar{\rho} = (H \cdot U)^{-1}` where
`H = \sum_{k=1}^K |\tilde{h}_k|^2`. -/
noncomputable def heteroEffectiveRho {K : ℕ} (hAbs ρ α : Fin K → ℝ) : ℝ :=
  1 / ((∑ k : Fin K, hAbs k ^ 2) * heteroU hAbs ρ α)

theorem heteroEffectiveRho_def {K : ℕ} (hAbs ρ α : Fin K → ℝ) :
    heteroEffectiveRho hAbs ρ α = 1 / ((∑ k : Fin K, hAbs k ^ 2) * heteroU hAbs ρ α) := by
  unfold heteroEffectiveRho; rfl

/-- Effective amplitude parameter `\bar{t} = \frac{\sigma_{\mathrm{cov}}^2 (1 - \bar{\rho})}
{2 \sigma_{\mathrm{rec}}^2 \bar{\rho}}`. -/
noncomputable def heteroTBar (σ_cov σ_rec ρ_bar : ℝ) : ℝ :=
  σ_cov ^ 2 * (1 - ρ_bar) / (2 * σ_rec ^ 2 * ρ_bar)

theorem heteroTBar_def (σ_cov σ_rec ρ_bar : ℝ) :
    heteroTBar σ_cov σ_rec ρ_bar = σ_cov ^ 2 * (1 - ρ_bar) / (2 * σ_rec ^ 2 * ρ_bar) := by
  unfold heteroTBar; rfl

/-- Tangent-plane quadrature noise variance `V_Q`. -/
noncomputable def heteroVQ {K : ℕ} (P σ_A σ_cov : ℝ) (hAbs ρ α : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, paramB P hAbs α k ^ 2) * σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2

theorem heteroVQ_def {K : ℕ} (P σ_A σ_cov : ℝ) (hAbs ρ α : Fin K → ℝ) :
    heteroVQ P σ_A σ_cov hAbs ρ α =
      (∑ k : Fin K, paramB P hAbs α k ^ 2) * σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2 := by
  unfold heteroVQ; rfl

/-- Tangent-plane in-phase-magnitude noise variance `V_{IM}`. -/
noncomputable def heteroVIM {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) : ℝ :=
  let A := paramA P σ_cov σ_rec hAbs ρ α β
  (∑ k : Fin K,
      (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
        paramB' P σ_cov σ_rec hAbs ρ α β k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
      σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2

theorem heteroVIM_def {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) :
    heteroVIM P σ_A σ_cov σ_rec hAbs ρ α β =
      (∑ k : Fin K,
          (paramB P hAbs α k / Real.sqrt (1 + paramA P σ_cov σ_rec hAbs ρ α β ^ 2) +
            paramB' P σ_cov σ_rec hAbs ρ α β k * paramA P σ_cov σ_rec hAbs ρ α β /
              Real.sqrt (1 + paramA P σ_cov σ_rec hAbs ρ α β ^ 2)) ^ 2) *
          σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2 := by
  unfold heteroVIM; dsimp only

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

private lemma inv_sum_weighted_sq_le {K : ℕ} {u w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hu : ∑ k : Fin K, u k = 1) (hU : 0 < ∑ k : Fin K, u k ^ 2 / w k) :
    1 / (∑ k : Fin K, u k ^ 2 / w k) ≤ ∑ k : Fin K, w k ∧
      (1 / (∑ k : Fin K, u k ^ 2 / w k) = ∑ k : Fin K, w k ↔
        ∀ i j : Fin K, u i / w i = u j / w j) := by
  let a : Fin K → ℝ := fun k ↦ u k / Real.sqrt (w k)
  let b : Fin K → ℝ := fun k ↦ Real.sqrt (w k)
  have ha2 : ∑ k : Fin K, a k ^ 2 = ∑ k : Fin K, u k ^ 2 / w k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt (hw k).le]
  have hb2 : ∑ k : Fin K, b k ^ 2 = ∑ k : Fin K, w k := by
    refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hw k).le
  have hab : ∑ k : Fin K, a k * b k = 1 := by
    calc
      ∑ k : Fin K, a k * b k = ∑ k : Fin K, u k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [a, b]
        field_simp [(Real.sqrt_pos.mpr (hw k)).ne']
      _ = 1 := hu
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) a b
  rw [hab, one_pow, ha2, hb2] at hcs
  refine ⟨(div_le_iff₀ hU).mpr (by linarith), ?_⟩
  rw [div_eq_iff hU.ne', eq_comm, mul_comm, ← one_pow 2, ← hab, ← ha2, ← hb2,
    lagrange_sum_sq_eq_iff]
  refine ⟨fun hall i j ↦ ?_, fun hall i j ↦ ?_⟩
  · have h := hall i j
    dsimp only [a, b] at h
    have hsqi : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i).le
    have hsqj : Real.sqrt (w j) ^ 2 = w j := Real.sq_sqrt (hw j).le
    have hsi : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    have hsj : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
    rw [div_eq_div_iff (hw i).ne' (hw j).ne']
    calc
      u i * w j =
          (u i / Real.sqrt (w i) * Real.sqrt (w j)) * Real.sqrt (w i) * Real.sqrt (w j) := by
        field_simp [hsi, hsj]
        rw [hsqj]
      _ = (u j / Real.sqrt (w j) * Real.sqrt (w i)) * Real.sqrt (w i) * Real.sqrt (w j) := by
        rw [h]
      _ = u j * w i := by
        field_simp [hsi, hsj]
        rw [hsqi]
  · dsimp only [a, b]
    have h := hall i j
    rw [div_eq_div_iff (hw i).ne' (hw j).ne'] at h
    have hsqi : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i).le
    have hsqj : Real.sqrt (w j) ^ 2 = w j := Real.sq_sqrt (hw j).le
    have hsi : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    have hsj : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hsi hsj]
    calc
      u i * Real.sqrt (w j) * Real.sqrt (w j) = u i * w j := by
        rw [mul_assoc, ← sq, hsqj]
      _ = u j * w i := h
      _ = u j * Real.sqrt (w i) * Real.sqrt (w i) := by
        rw [mul_assoc, ← sq, hsqi]

private lemma sum_norm_alpha_eq_one {K : ℕ} {hAbs α : Fin K → ℝ}
    (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) :
    ∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) * hAbs k = 1 := by
  calc
    ∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) * hAbs k = ∑ k : Fin K, α k / sumAlpha α := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hA', (hh k).ne']
    _ = (∑ k : Fin K, α k) / sumAlpha α := (Finset.sum_div _ _ _).symm
    _ = 1 := by rw [← sumAlpha_def]; exact div_self hA'

private lemma sum_norm_beta_eq_one {K : ℕ} {hAbs β : Fin K → ℝ}
    (hh : ∀ k, 0 < hAbs k) (hB' : sumBeta β ≠ 0) :
    ∑ k : Fin K, (β k / (sumBeta β * hAbs k)) * hAbs k = 1 := by
  calc
    ∑ k : Fin K, (β k / (sumBeta β * hAbs k)) * hAbs k = ∑ k : Fin K, β k / sumBeta β := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hB', (hh k).ne']
    _ = (∑ k : Fin K, β k) / sumBeta β := (Finset.sum_div _ _ _).symm
    _ = 1 := by rw [← sumBeta_def]; exact div_self hB'

theorem hetero_H_pos {K : ℕ} {hAbs α : Fin K → ℝ} (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) :
    0 < ∑ k : Fin K, hAbs k ^ 2 := by
  have hK_ne : Nonempty (Fin K) := by
    by_contra hK
    apply hA'
    rw [sumAlpha_def, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hK), Finset.sum_empty]
  obtain ⟨k₀⟩ := hK_ne
  exact lt_of_lt_of_le (sq_pos_of_pos (hh k₀))
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (hAbs k)) (Finset.mem_univ k₀))

theorem heteroSx_pos {K : ℕ} {hAbs α : Fin K → ℝ} (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) :
    0 < heteroSx hAbs α := by
  have hH : 0 < ∑ k : Fin K, hAbs k ^ 2 := hetero_H_pos hh hA'
  have hx := sum_norm_alpha_eq_one hh hA'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ α k / (sumAlpha α * hAbs k)) hAbs
  rw [hx, one_pow, ← heteroSx_def] at hcs
  exact pos_of_mul_pos_left (by linarith) hH.le

theorem heteroU_pos {K : ℕ} {hAbs ρ α : Fin K → ℝ} (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) :
    0 < heteroU hAbs ρ α := by
  rw [heteroU_def]
  exact lt_of_lt_of_le (heteroSx_pos hh hA') (by
    rw [heteroSx_def]
    exact Finset.sum_le_sum fun k _ ↦ le_div_self (sq_nonneg _) (hρ0 k) (hρ1 k).le)

theorem heteroV_pos {K : ℕ} {hAbs ρ β : Fin K → ℝ} (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hB' : sumBeta β ≠ 0) :
    0 < heteroV hAbs ρ β := by
  have hH : 0 < ∑ k : Fin K, hAbs k ^ 2 := by
    have hK_ne : Nonempty (Fin K) := by
      by_contra hK
      apply hB'
      rw [sumBeta_def, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hK), Finset.sum_empty]
    obtain ⟨k₀⟩ := hK_ne
    exact lt_of_lt_of_le (sq_pos_of_pos (hh k₀))
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (hAbs k)) (Finset.mem_univ k₀))
  have hy := sum_norm_beta_eq_one hh hB'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ β k / (sumBeta β * hAbs k)) hAbs
  rw [hy, one_pow] at hcs
  have hSy : 0 < ∑ k : Fin K, (β k / (sumBeta β * hAbs k)) ^ 2 :=
    pos_of_mul_pos_left (by linarith) hH.le
  rw [heteroV_def]
  exact lt_of_lt_of_le hSy (Finset.sum_le_sum fun k _ ↦
    le_div_self (sq_nonneg _) (sub_pos.mpr (hρ1 k)) (by linarith [hρ0 k]))

theorem hetero_U_cs_and_iff {K : ℕ} {hAbs ρ α : Fin K → ℝ} (hρ0 : ∀ k, 0 < ρ k)
    (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) :
    1 / heteroU hAbs ρ α ≤ ∑ k : Fin K, ρ k * hAbs k ^ 2 ∧
      (1 / heteroU hAbs ρ α = ∑ k : Fin K, ρ k * hAbs k ^ 2 ↔
        ∀ i j : Fin K,
          ((α i / (sumAlpha α * hAbs i)) * hAbs i) / (ρ i * hAbs i ^ 2) =
            ((α j / (sumAlpha α * hAbs j)) * hAbs j) / (ρ j * hAbs j ^ 2)) := by
  have hU_eq :
      ∑ k : Fin K, ((α k / (sumAlpha α * hAbs k)) * hAbs k) ^ 2 / (ρ k * hAbs k ^ 2) =
        heteroU hAbs ρ α := by
    rw [heteroU_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [(hh k).ne', (hρ0 k).ne']
  have hp := inv_sum_weighted_sq_le (u := fun k ↦ (α k / (sumAlpha α * hAbs k)) * hAbs k)
    (w := fun k ↦ ρ k * hAbs k ^ 2) (fun k ↦ mul_pos (hρ0 k) (sq_pos_of_pos (hh k)))
    (sum_norm_alpha_eq_one hh hA') (by rw [hU_eq]; exact heteroU_pos hρ0 hρ1 hh hA')
  simpa only [hU_eq] using hp

theorem hetero_V_cs_and_iff {K : ℕ} {hAbs ρ β : Fin K → ℝ} (hρ0 : ∀ k, 0 < ρ k)
    (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k) (hB' : sumBeta β ≠ 0) :
    1 / heteroV hAbs ρ β ≤ ∑ k : Fin K, (1 - ρ k) * hAbs k ^ 2 ∧
      (1 / heteroV hAbs ρ β = ∑ k : Fin K, (1 - ρ k) * hAbs k ^ 2 ↔
        ∀ i j : Fin K,
          ((β i / (sumBeta β * hAbs i)) * hAbs i) / ((1 - ρ i) * hAbs i ^ 2) =
            ((β j / (sumBeta β * hAbs j)) * hAbs j) / ((1 - ρ j) * hAbs j ^ 2)) := by
  have hV_eq :
      ∑ k : Fin K, ((β k / (sumBeta β * hAbs k)) * hAbs k) ^ 2 / ((1 - ρ k) * hAbs k ^ 2) =
        heteroV hAbs ρ β := by
    rw [heteroV_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [(hh k).ne', (sub_pos.mpr (hρ1 k)).ne']
  have hp := inv_sum_weighted_sq_le (u := fun k ↦ (β k / (sumBeta β * hAbs k)) * hAbs k)
    (w := fun k ↦ (1 - ρ k) * hAbs k ^ 2)
    (fun k ↦ mul_pos (sub_pos.mpr (hρ1 k)) (sq_pos_of_pos (hh k)))
    (sum_norm_beta_eq_one hh hB') (by rw [hV_eq]; exact heteroV_pos hρ0 hρ1 hh hB')
  simpa only [hV_eq] using hp

theorem hetero_Sx_cs_and_iff {K : ℕ} {hAbs α : Fin K → ℝ} (hh : ∀ k, 0 < hAbs k)
    (hA' : sumAlpha α ≠ 0) :
    1 / heteroSx hAbs α ≤ ∑ k : Fin K, hAbs k ^ 2 ∧
      (1 / heteroSx hAbs α = ∑ k : Fin K, hAbs k ^ 2 ↔
        ∀ i j : Fin K,
          ((α i / (sumAlpha α * hAbs i)) * hAbs i) / hAbs i ^ 2 =
            ((α j / (sumAlpha α * hAbs j)) * hAbs j) / hAbs j ^ 2) := by
  have hSx_eq :
      ∑ k : Fin K, ((α k / (sumAlpha α * hAbs k)) * hAbs k) ^ 2 / hAbs k ^ 2 =
        heteroSx hAbs α := by
    rw [heteroSx_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [(hh k).ne']
  have hp := inv_sum_weighted_sq_le (u := fun k ↦ (α k / (sumAlpha α * hAbs k)) * hAbs k)
    (w := fun k ↦ hAbs k ^ 2) (fun k ↦ sq_pos_of_pos (hh k))
    (sum_norm_alpha_eq_one hh hA') (by rw [hSx_eq]; exact heteroSx_pos hh hA')
  simpa only [hSx_eq] using hp

theorem heteroEffectiveRho_mem_Ioo {K : ℕ} {hAbs ρ α β : Fin K → ℝ} (hρ0 : ∀ k, 0 < ρ k)
    (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) (hB' : sumBeta β ≠ 0) :
    heteroEffectiveRho hAbs ρ α ∈ Set.Ioo 0 1 := by
  have hH := hetero_H_pos hh hA'
  have hU := heteroU_pos hρ0 hρ1 hh hA'
  have hV := heteroV_pos hρ0 hρ1 hh hB'
  have hU_cs := (hetero_U_cs_and_iff hρ0 hρ1 hh hA').1
  have hV_cs := (hetero_V_cs_and_iff hρ0 hρ1 hh hB').1
  have hUV : 1 / heteroU hAbs ρ α + 1 / heteroV hAbs ρ β ≤ ∑ k : Fin K, hAbs k ^ 2 := by
    calc
      1 / heteroU hAbs ρ α + 1 / heteroV hAbs ρ β
        ≤ ∑ k : Fin K, ρ k * hAbs k ^ 2 + ∑ k : Fin K, (1 - ρ k) * hAbs k ^ 2 :=
          add_le_add hU_cs hV_cs
      _ = ∑ k : Fin K, hAbs k ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Set.mem_Ioo, heteroEffectiveRho_def]
  refine ⟨by positivity, ?_⟩
  have hlt : 1 / heteroU hAbs ρ α < ∑ k : Fin K, hAbs k ^ 2 := by linarith [one_div_pos.mpr hV]
  rw [div_lt_one (mul_pos hH hU)]
  exact (div_lt_iff₀ hU).mp hlt

theorem hetero_reduction_ineqs {K : ℕ} {P σ_A σ_cov σ_rec : ℝ} {hAbs ρ α β : Fin K → ℝ}
    (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k)
    (hA' : sumAlpha α ≠ 0) (hB' : sumBeta β ≠ 0) :
    let H := ∑ k : Fin K, hAbs k ^ 2
    let ρ_bar := heteroEffectiveRho hAbs ρ α
    let A := paramA P σ_cov σ_rec hAbs ρ α β
    let t_bar := heteroTBar σ_cov σ_rec ρ_bar
    let VQ := heteroVQ P σ_A σ_cov hAbs ρ α
    let VIM := heteroVIM P σ_A σ_cov σ_rec hAbs ρ α β
    0 < VQ ∧ 0 < VIM ∧
      VQ = heteroSx hAbs α / P * σ_A ^ 2 + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) ∧
      ((1 + A ^ 2) / (P * H)) * σ_A ^ 2 ≤ VIM - (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) ∧
      (1 + A ^ 2) / (1 + t_bar) ≤ 1 ∧
      (1 / (P * H)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) ≤ VQ ∧
      ((1 + A ^ 2) / (P * H)) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) ≤ VIM ∧
      ((1 / (P * H)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)) *
        (((1 + A ^ 2) / (P * H)) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))) =
        (1 + A ^ 2) * ((1 / (P * H)) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar) ∧
      paramA P σ_cov σ_rec hAbs ρ α β ^ 2 =
        (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * (heteroU hAbs ρ α / heteroV hAbs ρ β) ∧
      Real.logb 2 (1 + A ^ 2) +
          (-2 * Real.logb 2 (P * H) + Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar)) ≤
        Real.logb 2 VQ + Real.logb 2 VIM ∧
      approxMI P σ_A σ_cov σ_rec hAbs ρ α β =
        (1 / 2 : ℝ) * Real.logb 2 (1 + A ^ 2) -
          (1 / 2 : ℝ) * Real.logb 2 VQ - (1 / 2 : ℝ) * Real.logb 2 VIM := by
  dsimp only
  set H : ℝ := ∑ k : Fin K, hAbs k ^ 2
  set Sx : ℝ := heteroSx hAbs α
  set U : ℝ := heteroU hAbs ρ α
  set V : ℝ := heteroV hAbs ρ β
  set ρ_bar : ℝ := heteroEffectiveRho hAbs ρ α
  set A : ℝ := paramA P σ_cov σ_rec hAbs ρ α β
  set t_bar : ℝ := heteroTBar σ_cov σ_rec ρ_bar
  set VQ : ℝ := heteroVQ P σ_A σ_cov hAbs ρ α
  set VIM : ℝ := heteroVIM P σ_A σ_cov σ_rec hAbs ρ α β
  have hH_pos : 0 < H := hetero_H_pos hh hA'
  have hSx_pos : 0 < Sx := heteroSx_pos hh hA'
  have hU_pos : 0 < U := heteroU_pos hρ0 hρ1 hh hA'
  have hV_pos : 0 < V := heteroV_pos hρ0 hρ1 hh hB'
  obtain ⟨hρb0, hρb1⟩ := heteroEffectiveRho_mem_Ioo hρ0 hρ1 hh hA' hB'
  have h1ρb : 0 < 1 - ρ_bar := sub_pos.mpr hρb1
  have hH_ne : (∑ k : Fin K, hAbs k ^ 2) ≠ 0 := hH_pos.ne'
  have hU_ne : heteroU hAbs ρ α ≠ 0 := hU_pos.ne'
  have hU_rho : U = 1 / (H * ρ_bar) := by
    dsimp only [ρ_bar, H, U]
    rw [heteroEffectiveRho_def]
    field_simp [hH_ne, hU_ne]
  have hUV_sum : 1 / U + 1 / V ≤ H := by
    have hU_cs := (hetero_U_cs_and_iff hρ0 hρ1 hh hA').1
    have hV_cs := (hetero_V_cs_and_iff hρ0 hρ1 hh hB').1
    calc
      1 / U + 1 / V ≤ ∑ k : Fin K, ρ k * hAbs k ^ 2 + ∑ k : Fin K, (1 - ρ k) * hAbs k ^ 2 :=
        add_le_add hU_cs hV_cs
      _ = H := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hV_inv_le : 1 / V ≤ H * (1 - ρ_bar) := by
    have h1 : 1 - ρ_bar = (H * U - 1) / (H * U) := by
      dsimp only [ρ_bar, H, U]
      rw [heteroEffectiveRho_def]
      field_simp [hH_ne, hU_ne]
    rw [h1]
    have h2 : H * ((H * U - 1) / (H * U)) = H - 1 / U := by
      field_simp [hH_pos.ne', hU_pos.ne']
    linarith [hUV_sum, h2]
  have hsumB : ∑ k : Fin K, paramB P hAbs α k ^ 2 = Sx / P := by
    simp only [paramB_def]
    dsimp only [Sx]
    rw [heteroSx_def]
    calc
      ∑ k : Fin K, (α k / (sumAlpha α * Real.sqrt P * hAbs k)) ^ 2
        = ∑ k : Fin K, (1 / P) * (α k / (sumAlpha α * hAbs k)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
          have hP_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
          field_simp [hA', (hh k).ne', hP_pos.ne']
          rw [hsqP]
      _ = (∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) ^ 2) / P := by
          rw [← Finset.mul_sum]; ring
  have hcd : cdNoiseWeightSum P hAbs ρ α = sumAlpha α ^ 2 * U / P := by
    dsimp only [U]
    rw [cdNoiseWeightSum_def, heteroU_def]
    calc
      ∑ k : Fin K, α k ^ 2 / (ρ k * P * hAbs k ^ 2)
        = ∑ k : Fin K, (sumAlpha α ^ 2 / P) * ((α k / (sumAlpha α * hAbs k)) ^ 2 / ρ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [hA', (hh k).ne', (hρ0 k).ne', hP.ne']
      _ = sumAlpha α ^ 2 * (∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) ^ 2 / ρ k) / P := by
          rw [← Finset.mul_sum]; ring
  have hC2 : paramC P hAbs ρ α ^ 2 = U / P := by
    rw [paramC_def, hcd, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hA', hP.ne']
  have hed : edNoiseWeightSum P hAbs ρ β = sumBeta β ^ 2 * V / P := by
    dsimp only [V]
    rw [edNoiseWeightSum_def, heteroV_def]
    calc
      ∑ k : Fin K, β k ^ 2 / ((1 - ρ k) * P * hAbs k ^ 2)
        = ∑ k : Fin K, (sumBeta β ^ 2 / P) * ((β k / (sumBeta β * hAbs k)) ^ 2 / (1 - ρ k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [hB', (hh k).ne', (sub_pos.mpr (hρ1 k)).ne', hP.ne']
      _ = sumBeta β ^ 2 * (∑ k : Fin K, (β k / (sumBeta β * hAbs k)) ^ 2 / (1 - ρ k)) / P := by
          rw [← Finset.mul_sum]; ring
  have hA_sq : A ^ 2 = (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * (U / V) := by
    dsimp only [A]
    rw [paramA_def, gammaParam_def, hcd, hed]
    have hsq1 : Real.sqrt (sumAlpha α ^ 2 * U / P) ^ 2 = sumAlpha α ^ 2 * U / P :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (sumBeta β ^ 2 * V / P) ^ 2 = sumBeta β ^ 2 * V / P :=
      Real.sq_sqrt (by positivity)
    have hsq_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne1 : Real.sqrt (sumBeta β ^ 2 * V / P) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    calc
      (Real.sqrt (sumAlpha α ^ 2 * U / P) * σ_cov /
          (Real.sqrt 2 * Real.sqrt (sumBeta β ^ 2 * V / P) * sumAlpha α * σ_rec) *
          sumBeta β) ^ 2
        = Real.sqrt (sumAlpha α ^ 2 * U / P) ^ 2 * σ_cov ^ 2 * sumBeta β ^ 2 /
            (Real.sqrt 2 ^ 2 * Real.sqrt (sumBeta β ^ 2 * V / P) ^ 2 *
              sumAlpha α ^ 2 * σ_rec ^ 2) := by ring
      _ = (sumAlpha α ^ 2 * U / P) * σ_cov ^ 2 * sumBeta β ^ 2 /
            (2 * (sumBeta β ^ 2 * V / P) * sumAlpha α ^ 2 * σ_rec ^ 2) := by
          rw [hsq1, hsq2, hsq_two]
      _ = (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * (U / V) := by
          field_simp [hA', hB', hP.ne', hV_pos.ne', hrec.ne']
  have hA_le_t : A ^ 2 ≤ t_bar := by
    rw [hA_sq, div_eq_mul_one_div U V, hU_rho]
    have hc_pos : 0 ≤ σ_cov ^ 2 / (2 * σ_rec ^ 2) := by positivity
    calc
      (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * ((1 / (H * ρ_bar)) * (1 / V))
        ≤ (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * ((1 / (H * ρ_bar)) * (H * (1 - ρ_bar))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hV_inv_le (by positivity)) hc_pos
      _ = t_bar := by
          dsimp only [t_bar]
          rw [heteroTBar_def]
          field_simp [hH_pos.ne', hρb0.ne', hrec.ne']
  have h1A : 0 < 1 + A ^ 2 := by positivity
  have hcs_comb :
      (1 + A ^ 2) ^ 2 ≤
        (∑ k : Fin K, (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) ^ 2) *
          H := by
    have hlin :
        ∑ k : Fin K,
            (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) * hAbs k =
          1 + A ^ 2 := by
      calc
        ∑ k : Fin K,
            (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) * hAbs k
          = ∑ k : Fin K,
              ((α k / (sumAlpha α * hAbs k)) * hAbs k +
                A ^ 2 * ((β k / (sumBeta β * hAbs k)) * hAbs k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k : Fin K, (α k / (sumAlpha α * hAbs k)) * hAbs k) +
              A ^ 2 * ∑ k : Fin K, (β k / (sumBeta β * hAbs k)) * hAbs k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 1 + A ^ 2 := by rw [sum_norm_alpha_eq_one hh hA', sum_norm_beta_eq_one hh hB']; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun k ↦ α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) hAbs
    rw [hlin] at hcs
    exact hcs
  have hsumIM_lb :
      (1 + A ^ 2) / (P * H) ≤
        ∑ k : Fin K,
          (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
            paramB' P σ_cov σ_rec hAbs ρ α β k * A / Real.sqrt (1 + A ^ 2)) ^ 2 := by
    have hsqA : Real.sqrt (1 + A ^ 2) ^ 2 = 1 + A ^ 2 := Real.sq_sqrt h1A.le
    have hsqP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
    have hγ : gammaParam P σ_cov σ_rec hAbs ρ α β = A / sumBeta β := by
      dsimp only [A]
      rw [paramA_def]
      field_simp [hB']
    have hid :
        ∑ k : Fin K,
            (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
              paramB' P σ_cov σ_rec hAbs ρ α β k * A / Real.sqrt (1 + A ^ 2)) ^ 2 =
          (∑ k : Fin K,
              (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) ^ 2) /
            (P * (1 + A ^ 2)) := by
      calc
        ∑ k : Fin K,
            (paramB P hAbs α k / Real.sqrt (1 + A ^ 2) +
              paramB' P σ_cov σ_rec hAbs ρ α β k * A / Real.sqrt (1 + A ^ 2)) ^ 2
          = ∑ k : Fin K,
              (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) ^ 2 /
                (P * (1 + A ^ 2)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [paramB_def, paramB'_def, hγ]
            have hnum_eq :
                α k / (sumAlpha α * Real.sqrt P * hAbs k) / Real.sqrt (1 + A ^ 2) +
                  A / sumBeta β * β k / (Real.sqrt P * hAbs k) * A / Real.sqrt (1 + A ^ 2) =
                (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) /
                  (Real.sqrt P * Real.sqrt (1 + A ^ 2)) := by
              field_simp [hA', hB', (hh k).ne', hP.ne', h1A.ne']
            rw [hnum_eq, div_pow, mul_pow, hsqP, hsqA]
        _ = (∑ k : Fin K,
              (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) ^ 2) /
              (P * (1 + A ^ 2)) := (Finset.sum_div _ _ _).symm
    rw [hid, div_le_div_iff₀ (mul_pos hP hH_pos) (mul_pos hP h1A)]
    have hmul : (1 + A ^ 2) * (P * (1 + A ^ 2)) = P * (1 + A ^ 2) ^ 2 := by ring
    have hmul2 :
        (∑ k : Fin K,
            (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) ^ 2) * (P * H) =
          P * ((∑ k : Fin K,
            (α k / (sumAlpha α * hAbs k) + A ^ 2 * (β k / (sumBeta β * hAbs k))) ^ 2) * H) := by
      ring
    rw [hmul, hmul2]
    exact mul_le_mul_of_nonneg_left hcs_comb hP.le
  have hUP_eq : U / P * σ_cov ^ 2 = (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by
    rw [hU_rho]
    field_simp [hP.ne', hH_pos.ne', hρb0.ne']
  have hVQ_eq : VQ = Sx / P * σ_A ^ 2 + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by
    dsimp only [VQ]
    rw [heteroVQ_def, hsumB, hC2, hUP_eq]
  have hSx_lb : 1 / H ≤ Sx := by
    have hcs := (div_le_iff₀ hSx_pos).mp (hetero_Sx_cs_and_iff hh hA').1
    exact (div_le_iff₀ hH_pos).mpr (by linarith)
  have hVQ_lb : (1 / (P * H)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) ≤ VQ := by
    rw [hVQ_eq]
    have hfac_nn : 0 ≤ σ_A ^ 2 / P := div_nonneg (sq_nonneg σ_A) hP.le
    calc
      (1 / (P * H)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)
        = (1 / H) * (σ_A ^ 2 / P) + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by ring
      _ ≤ Sx * (σ_A ^ 2 / P) + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hSx_lb hfac_nn) _
      _ = Sx / P * σ_A ^ 2 + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by ring
  have h1t : 0 < 1 + t_bar := by
    dsimp only [t_bar]; rw [heteroTBar_def]; positivity
  have hdiv_le : (1 + A ^ 2) / (1 + t_bar) ≤ 1 := (div_le_one h1t).mpr (by linarith)
  have hVIM_term1 :
      ((1 + A ^ 2) / (P * H)) * σ_A ^ 2 ≤ VIM - (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by
    dsimp only [VIM]
    rw [heteroVIM_def, hC2, hUP_eq]
    have hmul := mul_le_mul_of_nonneg_right hsumIM_lb (sq_nonneg σ_A)
    linarith
  have hVIM_lb :
      ((1 + A ^ 2) / (P * H)) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) ≤ VIM := by
    have hterm2 :
        ((1 + A ^ 2) / (P * H)) * ((σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) ≤
          (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by
      have hfac : 0 ≤ (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by positivity
      calc
        ((1 + A ^ 2) / (P * H)) * ((σ_cov ^ 2 / ρ_bar) / (1 + t_bar))
          = ((1 + A ^ 2) / (1 + t_bar)) * ((1 / (P * H)) * (σ_cov ^ 2 / ρ_bar)) := by ring
        _ ≤ 1 * ((1 / (P * H)) * (σ_cov ^ 2 / ρ_bar)) :=
            mul_le_mul_of_nonneg_right hdiv_le hfac
        _ = (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := one_mul _
    linarith [hVIM_term1, hterm2]
  have hS_rel :
      (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) =
        noiseFactorS σ_A σ_cov σ_rec ρ_bar := by
    rw [noiseFactorS_def σ_A σ_cov σ_rec ρ_bar hρb1.ne]
    dsimp only [t_bar]
    rw [heteroTBar_def]
    have h1 : 1 + σ_cov ^ 2 * (1 - ρ_bar) / (2 * σ_rec ^ 2 * ρ_bar) ≠ 0 := by positivity
    have h2 : σ_cov ^ 2 / ρ_bar + 2 * (σ_rec ^ 2 / (1 - ρ_bar)) ≠ 0 := by positivity
    field_simp [h1, h2, hρb0.ne', h1ρb.ne', hrec.ne']
    ring
  have hprod_eq :
      ((1 / (P * H)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)) *
          (((1 + A ^ 2) / (P * H)) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))) =
        (1 + A ^ 2) * ((1 / (P * H)) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar) := by
    rw [← hS_rel]; ring
  have hprod_lb :
      (1 + A ^ 2) * ((1 / (P * H)) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar) ≤ VQ * VIM := by
    have h1 : 0 < (1 / (P * H)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) := by positivity
    have h2 : 0 < ((1 + A ^ 2) / (P * H)) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) := by
      positivity
    rw [← hprod_eq]
    exact mul_le_mul hVQ_lb hVIM_lb h2.le (le_trans h1.le hVQ_lb)
  have hVQ_pos : 0 < VQ := lt_of_lt_of_le (by positivity) hVQ_lb
  have hVIM_pos : 0 < VIM := lt_of_lt_of_le (by positivity) hVIM_lb
  have hS_ρ_pos : 0 < noiseFactorS σ_A σ_cov σ_rec ρ_bar :=
    noiseFactorS_pos hA hcov hrec hρb0 hρb1
  have hlog_mono :
      Real.logb 2 (1 + A ^ 2) +
          (-2 * Real.logb 2 (P * H) + Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar)) ≤
        Real.logb 2 VQ + Real.logb 2 VIM := by
    have hm :=
      (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mpr hprod_lb
    rw [one_div ((P * H)), Real.logb_mul h1A.ne'
        (mul_pos (sq_pos_of_pos (inv_pos.mpr (mul_pos hP hH_pos))) hS_ρ_pos).ne',
      Real.logb_mul (sq_pos_of_pos (inv_pos.mpr (mul_pos hP hH_pos))).ne' hS_ρ_pos.ne',
      Real.logb_pow, Real.logb_inv,
      Real.logb_mul hVQ_pos.ne' hVIM_pos.ne'] at hm
    norm_num at hm
    linarith
  have happrox :
      approxMI P σ_A σ_cov σ_rec hAbs ρ α β =
        (1 / 2 : ℝ) * Real.logb 2 (1 + A ^ 2) -
          (1 / 2 : ℝ) * Real.logb 2 VQ - (1 / 2 : ℝ) * Real.logb 2 VIM := by
    dsimp only [VQ, VIM]
    rw [approxMI_def, heteroVQ_def, heteroVIM_def]
    have hA_comm : A ^ 2 + 1 = 1 + A ^ 2 := add_comm _ _
    dsimp only [A]
    rw [hA_comm]
  exact ⟨hVQ_pos, hVIM_pos, hVQ_eq, hVIM_term1, hdiv_le, hVQ_lb, hVIM_lb, hprod_eq, hA_sq,
    hlog_mono, happrox⟩

theorem approxMI_le_of_noiseFactorS_bound {K : ℕ} {P σ_A σ_cov σ_rec : ℝ}
    {hAbs ρ α β : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1) (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0)
    (hB' : sumBeta β ≠ 0)
    (hS_opt_pos : 0 < noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec))
    (hS_all :
      ∀ r : ℝ, 0 < r → r < 1 →
        noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) ≤
          noiseFactorS σ_A σ_cov σ_rec r) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ α β ≤ maxApproxMI P σ_A σ_cov σ_rec hAbs := by
  obtain ⟨hρb0, hρb1⟩ := heteroEffectiveRho_mem_Ioo hρ0 hρ1 hh hA' hB'
  obtain ⟨_, _, _, _, _, _, _, _, _, hlog_mono, happrox⟩ :=
    hetero_reduction_ineqs (P := P) (σ_A := σ_A) (σ_cov := σ_cov) (σ_rec := σ_rec)
      hP hA hcov hrec hρ0 hρ1 hh hA' hB'
  have hS_ρ_pos : 0 < noiseFactorS σ_A σ_cov σ_rec (heteroEffectiveRho hAbs ρ α) :=
    noiseFactorS_pos hA hcov hrec hρb0 hρb1
  have hS_opt :
      noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) ≤
        noiseFactorS σ_A σ_cov σ_rec (heteroEffectiveRho hAbs ρ α) :=
    hS_all (heteroEffectiveRho hAbs ρ α) hρb0 hρb1
  have hlog_S :
      Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) ≤
        Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (heteroEffectiveRho hAbs ρ α)) :=
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hS_opt_pos hS_ρ_pos).mpr hS_opt
  have hPH : ∑ k : Fin K, P * hAbs k ^ 2 = P * ∑ k : Fin K, hAbs k ^ 2 := by
    rw [← Finset.mul_sum]
  rw [happrox, maxApproxMI_def, hPH]
  linarith

end Papers.arxiv_2303_04321
