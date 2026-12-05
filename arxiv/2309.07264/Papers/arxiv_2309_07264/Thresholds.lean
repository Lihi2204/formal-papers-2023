module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07264.TestCounts

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tropical DD Thresholds and Maximizing-Level Asymptotics (`arXiv:2309.07264v2`, Sec. 6.4 & 7)

Formalization of the Tropical DD survival probability `\psi_r(\nu)`, threshold functions
`T_\infty(\nu)`, `T_r(\nu)`, `T_{\mathrm{fin}}(\nu)`, and `T_{\mathrm{DD}}(\nu)`, together with
the deterministic and asymptotic properties of a maximizing defectivity level `r^*` attaining
`T_{\mathrm{fin}}(\nu) = \max_r T_r(\nu)` from Sections 6.4 and 7 of *Small Error Algorithms for
Tropical Group Testing* by Paligadu, Johnson, and Aldridge (`arXiv:2309.07264v2`,
`revised.tex`, lines 686–696, 932–942, 1013–1101).

## Main declarations

- **DD threshold functions**:
  `ddPsi`, `ddPsi_def`, `ddPsi_eq_pow`, `ddPsi_nonneg`, `ddPsi_pos`, `ddPsi_le_one`,
  `ddPsi_antitone`, `ddPsi_top_le`, `ddPsi_top_eq_pow`, `tendsto_ddPsi_top_exp_neg`, `ddTInf`,
  `ddTInf_def`, `ddTLevel`, `ddTLevel_def`, `ddTLevel_nonneg`, `ddTFin`, `ddTFin_def`,
  `ddTFin_nonneg`, `ddTAchieve`, `ddTAchieve_def`, `exists_ddTFin_eq_ddTLevel`,
  `ddTLevel_le_ddTFin`, `ddTInf_le_ddTAchieve`, `ddTFin_le_ddTAchieve`,
  `ddTLevel_le_ddTAchieve`, `ddPsi_top_mul_ddTInf`, `ddPsi_mul_ddTLevel`.
- **Maximizing-level growth**:
  `tendsto_dd_max_level_mul_log_total_div_atTop`, `tendsto_dd_max_level_atTop`,
  `tendsto_dd_max_level_mul_log_div_atTop`, `tendsto_ddTFin_atTop`.

## Source correspondence

- `revised.tex` lines 687–695: `ddPsi`, `ddTInf`, `ddTLevel`,
  `ddTAchieve`.
- `revised.tex` lines 940, 1014, 1068:
  `ddTFin`, `exists_ddTFin_eq_ddTLevel`, `tendsto_dd_max_level_atTop`,
  `tendsto_dd_max_level_mul_log_div_atTop`, `tendsto_ddTFin_atTop`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators Topology

namespace Papers.arxiv_2309_07264

@[expose] public section

/-! ### Tropical DD thresholds -/

/-- Level-`r` survival probability `\psi_r(\nu) = (1 - \nu / K)^{\sum_{t \le r} K_t}`. -/
noncomputable def ddPsi {d : ℕ} (K : Fin d → ℕ) (ν : ℝ) (r : Fin d) : ℝ :=
  levelTailAvoidProb K (ν / ((∑ t, K t : ℕ) : ℝ)) r

/-- Definitional unfolding of `ddPsi`. -/
theorem ddPsi_def {d : ℕ} (K : Fin d → ℕ) (ν : ℝ) (r : Fin d) :
    ddPsi K ν r = levelTailAvoidProb K (ν / ((∑ t, K t : ℕ) : ℝ)) r := rfl

/-- Power formula `ddPsi K ν r = (1 - ν / K) ^ (\sum_{t \le r} K_t)`. -/
theorem ddPsi_eq_pow {d : ℕ} (K : Fin d → ℕ) (ν : ℝ) (r : Fin d) :
    ddPsi K ν r = (1 - ν / ((∑ t, K t : ℕ) : ℝ)) ^ (∑ t ∈ Finset.Iic r, K t) :=
  levelTailAvoidProb_eq_pow K _ r

/-- Nonnegativity of `ddPsi` when `ν ≤ ∑ t, K t`. -/
theorem ddPsi_nonneg {d : ℕ} (K : Fin d → ℕ) {ν : ℝ}
    (hν : ν ≤ ((∑ t, K t : ℕ) : ℝ)) (r : Fin d) :
    0 ≤ ddPsi K ν r := by
  rw [ddPsi_def]
  refine levelTailAvoidProb_nonneg K ?_ r
  by_cases hsum : ((∑ t, K t : ℕ) : ℝ) = 0
  · simp [hsum]
  · exact div_le_one_of_le₀ hν (Nat.cast_nonneg _)

/-- Positivity of `ddPsi` when `ν < ∑ t, K t` and `0 < ∑ t, K t`. -/
theorem ddPsi_pos {d : ℕ} (K : Fin d → ℕ) {ν : ℝ}
    (hsum : 0 < ∑ t, K t) (hν : ν < ((∑ t, K t : ℕ) : ℝ)) (r : Fin d) :
    0 < ddPsi K ν r := by
  rw [ddPsi_eq_pow]
  have hsum_pos : (0 : ℝ) < ((∑ t, K t : ℕ) : ℝ) := Nat.cast_pos.mpr hsum
  exact pow_pos (sub_pos.mpr ((div_lt_one hsum_pos).mpr hν)) _

/-- Upper bound `ddPsi K ν r ≤ 1` when `0 ≤ ν ≤ ∑ t, K t`. -/
theorem ddPsi_le_one {d : ℕ} (K : Fin d → ℕ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hνK : ν ≤ ((∑ t, K t : ℕ) : ℝ)) (r : Fin d) : ddPsi K ν r ≤ 1 := by
  rw [ddPsi_def]
  refine levelTailAvoidProb_le_one K (div_nonneg hν0 (Nat.cast_nonneg _)) ?_ r
  exact div_le_one_of_le₀ hνK (Nat.cast_nonneg _)

/-- Antitonicity of `ddPsi K ν` in the defectivity level `r`. -/
theorem ddPsi_antitone {d : ℕ} (K : Fin d → ℕ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hνK : ν ≤ ((∑ t, K t : ℕ) : ℝ)) : Antitone (ddPsi K ν) := by
  intro r s hrs
  rw [ddPsi_def, ddPsi_def]
  exact levelTailAvoidProb_antitone K (div_nonneg hν0 (Nat.cast_nonneg _))
    (div_le_one_of_le₀ hνK (Nat.cast_nonneg _)) hrs

/-- Top-level minimum property `ddPsi K ν ⊤ ≤ ddPsi K ν r`. -/
theorem ddPsi_top_le {d : ℕ} [NeZero d] (K : Fin d → ℕ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hνK : ν ≤ ((∑ t, K t : ℕ) : ℝ)) (r : Fin d) : ddPsi K ν ⊤ ≤ ddPsi K ν r :=
  ddPsi_antitone K hν0 hνK le_top

/-- Formula `ddPsi K ν ⊤ = (1 - ν / K) ^ K`. -/
theorem ddPsi_top_eq_pow {d : ℕ} [NeZero d] (K : Fin d → ℕ) (ν : ℝ) :
    ddPsi K ν ⊤ = (1 - ν / ((∑ t, K t : ℕ) : ℝ)) ^ (∑ t, K t) := by
  rw [ddPsi_eq_pow, Finset.Iic_top]

/-- Asymptotic limit `ddPsi (K n) ν ⊤ → Real.exp (-ν)` as `∑ t, K n t → ∞`. -/
theorem tendsto_ddPsi_top_exp_neg {d : ℕ} [NeZero d] {K : ℕ → Fin d → ℕ}
    (hK : Tendsto (fun n ↦ ∑ t, K n t) atTop atTop) (ν : ℝ) :
    Tendsto (fun n ↦ ddPsi (K n) ν ⊤) atTop (𝓝 (Real.exp (-ν))) := by
  have hlim := (Real.tendsto_one_add_div_pow_exp (-ν)).comp hK
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ddPsi_top_eq_pow, sub_eq_add_neg, neg_div]

/-- Non-defective threshold `T_\infty(\nu) = K \ln(N / K) / (\nu \psi_d(\nu))`. -/
noncomputable def ddTInf {d : ℕ} [NeZero d] (N : ℕ) (K : Fin d → ℕ) (ν : ℝ) : ℝ :=
  (1 / (ν * ddPsi K ν ⊤)) * ((∑ t, K t : ℕ) : ℝ) *
    Real.log ((N : ℝ) / ((∑ t, K t : ℕ) : ℝ))

/-- Definitional unfolding of `ddTInf`. -/
theorem ddTInf_def {d : ℕ} [NeZero d] (N : ℕ) (K : Fin d → ℕ) (ν : ℝ) :
    ddTInf N K ν =
      (1 / (ν * ddPsi K ν ⊤)) * ((∑ t, K t : ℕ) : ℝ) *
        Real.log ((N : ℝ) / ((∑ t, K t : ℕ) : ℝ)) := rfl

/-- Level-`r` threshold `T_r(\nu) = K \ln(K_r) / (\nu \psi_r(\nu))`. -/
noncomputable def ddTLevel {d : ℕ} (K : Fin d → ℕ) (ν : ℝ) (r : Fin d) : ℝ :=
  (1 / (ν * ddPsi K ν r)) * ((∑ t, K t : ℕ) : ℝ) * Real.log (K r)

/-- Definitional unfolding of `ddTLevel`. -/
theorem ddTLevel_def {d : ℕ} (K : Fin d → ℕ) (ν : ℝ) (r : Fin d) :
    ddTLevel K ν r = (1 / (ν * ddPsi K ν r)) * ((∑ t, K t : ℕ) : ℝ) * Real.log (K r) := rfl

/-- Nonnegativity of `ddTLevel` when `0 ≤ ν ≤ ∑ t, K t`. -/
theorem ddTLevel_nonneg {d : ℕ} (K : Fin d → ℕ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hνK : ν ≤ ((∑ t, K t : ℕ) : ℝ)) (r : Fin d) : 0 ≤ ddTLevel K ν r := by
  rw [ddTLevel_def]
  exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (mul_nonneg hν0 (ddPsi_nonneg K hνK r)))
    (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)

/-- Finite-level converse threshold `T_{\mathrm{fin}}(\nu) = \max_r T_r(\nu)`. -/
noncomputable def ddTFin {d : ℕ} [NeZero d] (K : Fin d → ℕ) (ν : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (ddTLevel K ν)

/-- Definitional unfolding of `ddTFin`. -/
theorem ddTFin_def {d : ℕ} [NeZero d] (K : Fin d → ℕ) (ν : ℝ) :
    ddTFin K ν = Finset.univ.sup' Finset.univ_nonempty (ddTLevel K ν) := rfl

/-- Combined DD achievability threshold `\max\{T_\infty(\nu), T_d(\nu), \dots, T_1(\nu)\}`. -/
noncomputable def ddTAchieve {d : ℕ} [NeZero d] (N : ℕ) (K : Fin d → ℕ) (ν : ℝ) : ℝ :=
  max (ddTInf N K ν) (ddTFin K ν)

/-- Definitional unfolding of `ddTAchieve`. -/
theorem ddTAchieve_def {d : ℕ} [NeZero d] (N : ℕ) (K : Fin d → ℕ) (ν : ℝ) :
    ddTAchieve N K ν = max (ddTInf N K ν) (ddTFin K ν) := rfl

/-- There exists a defectivity level `r` attaining `ddTFin K ν = ddTLevel K ν r`. -/
theorem exists_ddTFin_eq_ddTLevel {d : ℕ} [NeZero d] (K : Fin d → ℕ) (ν : ℝ) :
    ∃ r : Fin d, ddTFin K ν = ddTLevel K ν r := by
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ddTLevel K ν)
  exact ⟨r, hr⟩

/-- Upper bound `ddTLevel K ν r ≤ ddTFin K ν`. -/
theorem ddTLevel_le_ddTFin {d : ℕ} [NeZero d] (K : Fin d → ℕ) (ν : ℝ) (r : Fin d) :
    ddTLevel K ν r ≤ ddTFin K ν :=
  Finset.le_sup' (ddTLevel K ν) (Finset.mem_univ r)

/-- Nonnegativity of `ddTFin` when `0 ≤ ν ≤ ∑ t, K t`. -/
theorem ddTFin_nonneg {d : ℕ} [NeZero d] (K : Fin d → ℕ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hνK : ν ≤ ((∑ t, K t : ℕ) : ℝ)) : 0 ≤ ddTFin K ν :=
  (ddTLevel_nonneg K hν0 hνK 0).trans (ddTLevel_le_ddTFin K ν 0)

/-- Lower bound `ddTInf N K ν ≤ ddTAchieve N K ν`. -/
theorem ddTInf_le_ddTAchieve {d : ℕ} [NeZero d] (N : ℕ) (K : Fin d → ℕ) (ν : ℝ) :
    ddTInf N K ν ≤ ddTAchieve N K ν := le_max_left _ _

/-- Lower bound `ddTFin K ν ≤ ddTAchieve N K ν`. -/
theorem ddTFin_le_ddTAchieve {d : ℕ} [NeZero d] (N : ℕ) (K : Fin d → ℕ) (ν : ℝ) :
    ddTFin K ν ≤ ddTAchieve N K ν := le_max_right _ _

/-- Lower bound `ddTLevel K ν r ≤ ddTAchieve N K ν`. -/
theorem ddTLevel_le_ddTAchieve {d : ℕ} [NeZero d] (N : ℕ) (K : Fin d → ℕ) (ν : ℝ) (r : Fin d) :
    ddTLevel K ν r ≤ ddTAchieve N K ν :=
  (ddTLevel_le_ddTFin K ν r).trans (ddTFin_le_ddTAchieve N K ν)

/-- Cancellation identity `\nu * ddPsi K \nu \top * ddTInf N K \nu = K * \ln(N / K)`. -/
theorem ddPsi_top_mul_ddTInf {d : ℕ} [NeZero d] {N : ℕ} {K : Fin d → ℕ} {ν : ℝ}
    (hν0 : ν ≠ 0) (hsum : 0 < ∑ t, K t) (hνK : ν < ((∑ t, K t : ℕ) : ℝ)) :
    ν * ddPsi K ν ⊤ * ddTInf N K ν =
      ((∑ t, K t : ℕ) : ℝ) * Real.log ((N : ℝ) / ((∑ t, K t : ℕ) : ℝ)) := by
  have hpsi : ddPsi K ν ⊤ ≠ 0 := (ddPsi_pos K hsum hνK ⊤).ne'
  rw [ddTInf_def]; field_simp [hν0, hpsi]

/-- Cancellation identity `\nu * ddPsi K \nu r * ddTLevel K \nu r = K * \ln(K r)`. -/
theorem ddPsi_mul_ddTLevel {d : ℕ} {K : Fin d → ℕ} {ν : ℝ} (hν0 : ν ≠ 0)
    (hsum : 0 < ∑ t, K t) (hνK : ν < ((∑ t, K t : ℕ) : ℝ)) (r : Fin d) :
    ν * ddPsi K ν r * ddTLevel K ν r = ((∑ t, K t : ℕ) : ℝ) * Real.log (K r) := by
  have hpsi : ddPsi K ν r ≠ 0 := (ddPsi_pos K hsum hνK r).ne'
  rw [ddTLevel_def]; field_simp [hν0, hpsi]

/-! ### Asymptotic properties of a maximizing level `r*` -/

private lemma exists_max_levelCount {d : ℕ} [NeZero d] (K : Fin d → ℕ) :
    ∃ r₀ : Fin d, (∀ r : Fin d, K r ≤ K r₀) ∧ ((∑ t, K t : ℕ) : ℝ) / d ≤ K r₀ := by
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty K
  have hmax : ∀ r : Fin d, K r ≤ K r₀ := fun r ↦ hr₀ ▸ Finset.le_sup' K (Finset.mem_univ r)
  have hsum : ∑ t : Fin d, K t ≤ d * K r₀ := by
    calc ∑ t : Fin d, K t ≤ ∑ _ : Fin d, K r₀ := Finset.sum_le_sum fun t _ ↦ hmax t
      _ = d * K r₀ := by simp
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine ⟨r₀, hmax, (div_le_iff₀ hd).mpr ?_⟩
  exact_mod_cast (by simpa [mul_comm] using hsum : ∑ t : Fin d, K t ≤ K r₀ * d)

private noncomputable def levelTowerBound (ν : ℝ) (d : ℕ) (M : ℝ) : ℕ → ℝ
  | 0 => max M 1
  | j + 1 => levelTowerBound ν d M j * Real.exp (ν * d * levelTowerBound ν d M j)

private lemma one_le_levelTowerBound {ν : ℝ} {d : ℕ} (M : ℝ) (hν : 0 ≤ ν) (j : ℕ) :
    1 ≤ levelTowerBound ν d M j := by
  induction j with
  | zero => exact le_max_right M 1
  | succ j ih =>
    have h0 : 0 ≤ ν * d * levelTowerBound ν d M j :=
      mul_nonneg (mul_nonneg hν (Nat.cast_nonneg d)) (zero_le_one.trans ih)
    exact ih.trans (le_mul_of_one_le_right (zero_le_one.trans ih) (Real.one_le_exp h0))

private lemma levelTowerBound_mono {ν : ℝ} {d : ℕ} (M : ℝ) (hν : 0 ≤ ν) :
    Monotone (levelTowerBound ν d M) :=
  monotone_nat_of_le_succ fun j ↦
    le_mul_of_one_le_right (zero_le_one.trans (one_le_levelTowerBound M hν j))
      (Real.one_le_exp (mul_nonneg (mul_nonneg hν (Nat.cast_nonneg d))
        (zero_le_one.trans (one_le_levelTowerBound M hν j))))

private lemma ddPsi_split_lt {d : ℕ} (K : Fin d → ℕ) (ν : ℝ) {t r : Fin d} (htr : t < r) :
    ddPsi K ν r =
      ddPsi K ν t * (1 - ν / ((∑ u, K u : ℕ) : ℝ)) ^ (∑ u ∈ Finset.Ioc t r, K u) := by
  rw [ddPsi_eq_pow, ddPsi_eq_pow, ← pow_add]
  congr 1
  have hdisj : Disjoint (Finset.Iic t) (Finset.Ioc t r) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [Finset.mem_Iic, Finset.mem_Ioc] at hu1 hu2
    exact absurd (hu2.1.trans_le hu1) (lt_irrefl _)
  have hunion : Finset.Iic r = Finset.Iic t ∪ Finset.Ioc t r := by
    ext u; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
    exact ⟨fun hur ↦ (le_or_gt u t).imp id fun htu ↦ ⟨htu, hur⟩,
      fun h ↦ h.elim (fun hut ↦ hut.trans htr.le) fun htr' ↦ htr'.2⟩
  rw [hunion, Finset.sum_union hdisj]

private lemma dd_max_level_mul_log_total_div_ge {d : ℕ} [NeZero d] {K : Fin d → ℕ} {ν M : ℝ}
    (hν0 : 0 < ν) (hνK : ν < ((∑ t, K t : ℕ) : ℝ)) (hK2d : 2 * d ≤ ∑ t, K t)
    {rStar : Fin d} (hrStar : ∀ r : Fin d, ddTLevel K ν r ≤ ddTLevel K ν rStar)
    (hlog : levelTowerBound ν d M d < Real.log ((∑ t, K t : ℕ) : ℝ) / d) :
    max M 1 ≤ (K rStar : ℝ) * Real.log ((∑ t, K t : ℕ) : ℝ) / ((∑ t, K t : ℕ) : ℝ) := by
  let Ktot : ℕ := ∑ t, K t
  have hKtot_nat : 0 < Ktot := lt_of_lt_of_le (Nat.mul_pos (by decide) (NeZero.pos d)) hK2d
  have hKtot_pos : (0 : ℝ) < Ktot := Nat.cast_pos.mpr hKtot_nat
  have hνK' : ν < (Ktot : ℝ) := hνK
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨r₀, _, hr₀_ge⟩ := exists_max_levelCount K
  have hr₀_ge' : (Ktot : ℝ) / d ≤ K r₀ := hr₀_ge
  have hKr₀_ge2 : 2 ≤ K r₀ := by
    have h1 : (2 : ℝ) ≤ (Ktot : ℝ) / d := by
      rw [le_div_iff₀ hd_pos]; exact_mod_cast hK2d
    have h2 : (2 : ℝ) ≤ K r₀ := h1.trans hr₀_ge'
    exact_mod_cast h2
  have hlog_r₀ : 0 < Real.log (K r₀) := Real.log_pos (by exact_mod_cast hKr₀_ge2)
  have hT_r₀ : 0 < ddTLevel K ν r₀ := by
    rw [ddTLevel_def]
    exact mul_pos (mul_pos (one_div_pos.mpr (mul_pos hν0 (ddPsi_pos K hKtot_nat hνK r₀)))
      hKtot_pos) hlog_r₀
  have hT_rStar : 0 < ddTLevel K ν rStar := hT_r₀.trans_le (hrStar r₀)
  have hKrStar_pos : 0 < K rStar := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    simp [ddTLevel_def, h0] at hT_rStar
  have hKtot_gt1 : 1 < Ktot := lt_of_lt_of_le (by have := NeZero.pos d; omega) hK2d
  have hlogKtot_nonneg : 0 ≤ Real.log Ktot := Real.log_natCast_nonneg Ktot
  let x : Fin d → ℝ := fun r ↦ (K r : ℝ) * Real.log Ktot / (Ktot : ℝ)
  have hx_nonneg : ∀ r, 0 ≤ x r := fun r ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogKtot_nonneg) hKtot_pos.le
  have hxt₀ : Real.log Ktot / d ≤ x r₀ := by
    dsimp only [x]
    rw [div_le_div_iff₀ hd_pos hKtot_pos]
    have h1 : (Ktot : ℝ) ≤ (K r₀ : ℝ) * d := (div_le_iff₀ hd_pos).mp hr₀_ge'
    nlinarith [hlogKtot_nonneg]
  by_contra hlt
  push Not at hlt
  have hlt' : x rStar < levelTowerBound ν d M 0 := hlt
  have hB0_le_Bd : levelTowerBound ν d M 0 ≤ levelTowerBound ν d M d :=
    levelTowerBound_mono M hν0.le (Nat.zero_le d)
  have hr₀_le : r₀ ≤ rStar := by
    by_contra hnot
    have hrStar_le : rStar ≤ r₀ := le_of_not_ge hnot
    have hpsi := ddPsi_antitone K hν0.le hνK.le hrStar_le
    have hT := hrStar r₀
    rw [ddTLevel_def, ddTLevel_def] at hT
    have hdiv1 : Real.log (K r₀) / (ν * ddPsi K ν r₀) ≤
        Real.log (K rStar) / (ν * ddPsi K ν rStar) := by
      have hmul := mul_le_mul_of_nonneg_right hT (inv_nonneg.mpr hKtot_pos.le)
      have ha : (1 / (ν * ddPsi K ν r₀) * (Ktot : ℝ) * Real.log (K r₀)) * (Ktot : ℝ)⁻¹ =
          Real.log (K r₀) / (ν * ddPsi K ν r₀) := by field_simp [hKtot_pos.ne']
      have hb : (1 / (ν * ddPsi K ν rStar) * (Ktot : ℝ) * Real.log (K rStar)) * (Ktot : ℝ)⁻¹ =
          Real.log (K rStar) / (ν * ddPsi K ν rStar) := by field_simp [hKtot_pos.ne']
      change (1 / (ν * ddPsi K ν r₀) * (Ktot : ℝ) * Real.log (K r₀)) * (Ktot : ℝ)⁻¹ ≤
          (1 / (ν * ddPsi K ν rStar) * (Ktot : ℝ) * Real.log (K rStar)) * (Ktot : ℝ)⁻¹ at hmul
      rwa [ha, hb] at hmul
    have hlog_le : Real.log (K r₀) ≤ Real.log (K rStar) := by
      have hden0 : 0 < ν * ddPsi K ν r₀ := mul_pos hν0 (ddPsi_pos K hKtot_nat hνK r₀)
      have hdenS : 0 < ν * ddPsi K ν rStar := mul_pos hν0 (ddPsi_pos K hKtot_nat hνK rStar)
      have hden_le : ν * ddPsi K ν r₀ ≤ ν * ddPsi K ν rStar :=
        mul_le_mul_of_nonneg_left hpsi hν0.le
      calc Real.log (K r₀)
          = (Real.log (K r₀) / (ν * ddPsi K ν r₀)) * (ν * ddPsi K ν r₀) :=
            (div_mul_cancel₀ _ hden0.ne').symm
        _ ≤ (Real.log (K rStar) / (ν * ddPsi K ν rStar)) * (ν * ddPsi K ν r₀) :=
            mul_le_mul_of_nonneg_right hdiv1 hden0.le
        _ ≤ (Real.log (K rStar) / (ν * ddPsi K ν rStar)) * (ν * ddPsi K ν rStar) :=
            mul_le_mul_of_nonneg_left hden_le
              (div_nonneg (Real.log_natCast_nonneg _) hdenS.le)
        _ = Real.log (K rStar) := div_mul_cancel₀ _ hdenS.ne'
    have hKr_le : (K r₀ : ℝ) ≤ K rStar :=
      (Real.log_le_log_iff (Nat.cast_pos.mpr (by omega))
        (Nat.cast_pos.mpr hKrStar_pos)).mp hlog_le
    have hxr_le : x r₀ ≤ x rStar :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKr_le hlogKtot_nonneg) hKtot_pos.le
    have hlog' : levelTowerBound ν d M d < Real.log Ktot / d := hlog
    have hlt_contr : levelTowerBound ν d M 0 < x rStar :=
      hB0_le_Bd.trans_lt (hlog'.trans_le (hxt₀.trans hxr_le))
    exact absurd hlt_contr (not_lt_of_ge hlt'.le)
  let S : ℕ → Finset (Fin d) :=
    fun j ↦ Finset.univ.filter fun t ↦ t ≤ rStar ∧ levelTowerBound ν d M j < x t
  have hS_card : ∀ j : ℕ, S j = ∅ ∨ (S j).card + j ≤ d := by
    intro j; induction j with
    | zero => exact Or.inr ((Finset.card_le_univ (S 0)).trans_eq (by simp))
    | succ j ih =>
      have hsub : S (j + 1) ⊆ S j := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at ht ⊢
        exact ⟨ht.1, (levelTowerBound_mono M hν0.le (Nat.le_succ j)).trans_lt ht.2⟩
      rcases ih with hemp | hle
      · left; exact Finset.subset_empty.mp (hemp ▸ hsub)
      · by_cases hne : (S j).Nonempty
        · right
          let t := (S j).max' hne
          have ht_mem : t ∈ S j := Finset.max'_mem (S j) hne
          have ht_prop : t ≤ rStar ∧ levelTowerBound ν d M j < x t := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, S] using ht_mem
          have hBj_ge1 : 1 ≤ levelTowerBound ν d M j := one_le_levelTowerBound M hν0.le j
          have hxr_lt_Bj : x rStar < levelTowerBound ν d M j :=
            hlt'.trans_le (levelTowerBound_mono M hν0.le (Nat.zero_le j))
          have ht_lt_rStar : t < rStar := lt_of_le_of_ne ht_prop.1 fun heq ↦ by
            rw [heq] at ht_prop; linarith
          have hKt_pos : 0 < K t := by
            by_contra h0; simp only [not_lt, Nat.le_zero] at h0
            have hx0 : x t = 0 := by simp [x, h0]
            linarith [ht_prop.2]
          have hu_le : ∀ u ∈ Finset.Ioc t rStar, x u ≤ levelTowerBound ν d M j := by
            intro u hu
            rw [Finset.mem_Ioc] at hu
            by_contra hnot; push Not at hnot
            have hu_mem : u ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.2, hnot⟩
            exact absurd (Finset.le_max' (S j) u hu_mem) (not_le_of_gt hu.1)
          have hpsi_eq := ddPsi_split_lt K ν ht_lt_rStar
          have hT := hrStar t
          rw [ddTLevel_def, ddTLevel_def, hpsi_eq] at hT
          have hcast_ioc : ((∑ u ∈ Finset.Ioc t rStar, K u : ℕ) : ℝ) =
              ∑ u ∈ Finset.Ioc t rStar, (K u : ℝ) := Nat.cast_sum _ _
          have hqpow_le : 1 - (∑ u ∈ Finset.Ioc t rStar, (K u : ℝ)) * (ν / (Ktot : ℝ)) ≤
              (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u) := by
            have h1 := one_add_mul_le_pow (a := -(ν / (Ktot : ℝ))) (by
              have := (div_le_one hKtot_pos).mpr hνK'.le
              linarith) (∑ u ∈ Finset.Ioc t rStar, K u)
            rw [hcast_ioc] at h1
            change 1 - (∑ u ∈ Finset.Ioc t rStar, (K u : ℝ)) * (ν / (Ktot : ℝ)) ≤
                (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u)
            linarith [show (1 + -(ν / (Ktot : ℝ))) ^ (∑ u ∈ Finset.Ioc t rStar, K u) =
                (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u) by ring_nf,
              show 1 + (∑ u ∈ Finset.Ioc t rStar, (K u : ℝ)) * -(ν / (Ktot : ℝ)) =
                1 - (∑ u ∈ Finset.Ioc t rStar, (K u : ℝ)) * (ν / (Ktot : ℝ)) by ring]
          have hpsi_t_pos : 0 < ddPsi K ν t := ddPsi_pos K hKtot_nat hνK t
          have hqpow_pos : 0 < (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u) :=
            pow_pos (sub_pos.mpr ((div_lt_one hKtot_pos).mpr hνK')) _
          have hlog_ineq : Real.log (K t) *
              (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u) ≤ Real.log (K rStar) := by
            have h1 : Real.log (K t) / (ν * ddPsi K ν t) ≤
                Real.log (K rStar) /
                  (ν * (ddPsi K ν t * (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u))) := by
              have hmul := mul_le_mul_of_nonneg_right hT (inv_nonneg.mpr hKtot_pos.le)
              have ha : (1 / (ν * ddPsi K ν t) * (Ktot : ℝ) * Real.log (K t)) * (Ktot : ℝ)⁻¹ =
                  Real.log (K t) / (ν * ddPsi K ν t) := by field_simp [hKtot_pos.ne']
              have hb : (1 / (ν * (ddPsi K ν t * (1 - ν / (Ktot : ℝ)) ^
                    (∑ u ∈ Finset.Ioc t rStar, K u))) * (Ktot : ℝ) * Real.log (K rStar)) *
                    (Ktot : ℝ)⁻¹ =
                  Real.log (K rStar) /
                    (ν * (ddPsi K ν t *
                      (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u))) := by
                field_simp [hKtot_pos.ne']
              change (1 / (ν * ddPsi K ν t) * (Ktot : ℝ) * Real.log (K t)) * (Ktot : ℝ)⁻¹ ≤
                  (1 / (ν * (ddPsi K ν t * (1 - ν / (Ktot : ℝ)) ^
                    (∑ u ∈ Finset.Ioc t rStar, K u))) * (Ktot : ℝ) * Real.log (K rStar)) *
                    (Ktot : ℝ)⁻¹ at hmul
              rwa [ha, hb] at hmul
            have hden : 0 < ν * (ddPsi K ν t *
                (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u)) :=
              mul_pos hν0 (mul_pos hpsi_t_pos hqpow_pos)
            have hmul2 := mul_le_mul_of_nonneg_right h1 hden.le
            have hlhs : Real.log (K t) / (ν * ddPsi K ν t) *
                (ν * (ddPsi K ν t * (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u))) =
                Real.log (K t) * (1 - ν / (Ktot : ℝ)) ^ (∑ u ∈ Finset.Ioc t rStar, K u) := by
              field_simp [hν0.ne', hpsi_t_pos.ne']
            rw [hlhs, div_mul_cancel₀ _ hden.ne'] at hmul2
            exact hmul2
          have hlog_diff : Real.log (K t) - Real.log (K rStar) ≤
              ν * (∑ u ∈ Finset.Ioc t rStar, (K u : ℝ) * Real.log (K t) / (Ktot : ℝ)) := by
            have hmul_b := mul_le_mul_of_nonneg_left hqpow_le (Real.log_natCast_nonneg (K t))
            have h3 : Real.log (K t) *
                (1 - (∑ u ∈ Finset.Ioc t rStar, (K u : ℝ)) * (ν / (Ktot : ℝ))) =
                Real.log (K t) -
                  ν * ∑ u ∈ Finset.Ioc t rStar, (K u : ℝ) * Real.log (K t) / (Ktot : ℝ) := by
              rw [Finset.sum_mul, Finset.mul_sum, mul_sub, mul_one]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; ring
            linarith [hmul_b, hlog_ineq, h3]
          have hsum_le : ∑ u ∈ Finset.Ioc t rStar, (K u : ℝ) * Real.log (K t) / (Ktot : ℝ) ≤
              (d : ℝ) * levelTowerBound ν d M j := by
            have hterm : ∀ u ∈ Finset.Ioc t rStar,
                (K u : ℝ) * Real.log (K t) / (Ktot : ℝ) ≤ levelTowerBound ν d M j := fun u hu ↦ by
              have hKt_le : (K t : ℝ) ≤ Ktot := by
                exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
              have hlog_le' : Real.log (K t) ≤ Real.log Ktot :=
                Real.log_le_log (Nat.cast_pos.mpr hKt_pos) hKt_le
              calc (K u : ℝ) * Real.log (K t) / (Ktot : ℝ)
                  ≤ (K u : ℝ) * Real.log Ktot / (Ktot : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hlog_le' (Nat.cast_nonneg _)) hKtot_pos.le
                _ = x u := rfl
                _ ≤ levelTowerBound ν d M j := hu_le u hu
            calc ∑ u ∈ Finset.Ioc t rStar, (K u : ℝ) * Real.log (K t) / (Ktot : ℝ)
                ≤ ∑ _ ∈ Finset.Ioc t rStar, levelTowerBound ν d M j := Finset.sum_le_sum hterm
              _ = ((Finset.Ioc t rStar).card : ℝ) * levelTowerBound ν d M j := by simp
              _ ≤ (d : ℝ) * levelTowerBound ν d M j := by
                  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hBj_ge1)
                  exact_mod_cast (Finset.card_le_univ (Finset.Ioc t rStar)).trans_eq (by simp)
          have hlog_diff_B : Real.log (K t) - Real.log (K rStar) ≤
              ν * d * levelTowerBound ν d M j := by
            calc Real.log (K t) - Real.log (K rStar)
                ≤ ν * ∑ u ∈ Finset.Ioc t rStar, (K u : ℝ) * Real.log (K t) / (Ktot : ℝ) :=
                  hlog_diff
              _ ≤ ν * ((d : ℝ) * levelTowerBound ν d M j) :=
                  mul_le_mul_of_nonneg_left hsum_le hν0.le
              _ = ν * d * levelTowerBound ν d M j := by ring
          have hratio : (K t : ℝ) / (K rStar : ℝ) ≤ Real.exp (ν * d * levelTowerBound ν d M j) := by
            rw [← Real.exp_log (Nat.cast_pos.mpr hKt_pos),
              ← Real.exp_log (Nat.cast_pos.mpr hKrStar_pos), ← Real.exp_sub]
            exact Real.exp_le_exp.mpr hlog_diff_B
          have hxt_le : x t ≤ levelTowerBound ν d M (j + 1) := by
            have hx_eq : x t = ((K t : ℝ) / (K rStar : ℝ)) * x rStar := by
              dsimp only [x]; field_simp [(Nat.cast_pos.mpr hKrStar_pos).ne']
            rw [hx_eq, levelTowerBound, mul_comm (levelTowerBound ν d M j)]
            exact mul_le_mul hratio hxr_lt_Bj.le (hx_nonneg rStar)
              (Real.exp_pos _).le
          have ht_not_mem : t ∉ S (j + 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt, S]
            intro _; exact hxt_le
          have hcard_lt : (S (j + 1)).card < (S j).card := by
            refine Finset.card_lt_card ⟨hsub, fun hsuper ↦ ht_not_mem (hsuper ht_mem)⟩
          omega
        · left
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact Finset.subset_empty.mp (hne ▸ hsub)
  have hSd_empty : S d = ∅ := by
    rcases hS_card d with h | h
    · exact h
    · have : (S d).card = 0 := by omega
      exact Finset.card_eq_zero.mp this
  have hlog' : levelTowerBound ν d M d < Real.log Ktot / d := hlog
  have hr₀_in : r₀ ∈ S d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_le, hlog'.trans_le hxt₀⟩
  rw [hSd_empty] at hr₀_in
  simp at hr₀_in

/-- For fixed `d ≥ 1` and `ν > 0`, any sequence of levels `rStar n` maximizing `ddTLevel (K n) ν`
satisfies `(K n (rStar n) / ∑ r, K n r) * log (∑ r, K n r) → ∞` whenever `∑ r, K n r → ∞`. -/
theorem tendsto_dd_max_level_mul_log_total_div_atTop {d : ℕ} [NeZero d] {K : ℕ → Fin d → ℕ}
    {ν : ℝ} (hν0 : 0 < ν) (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    {rStar : ℕ → Fin d} (hrStar : ∀ n r, ddTLevel (K n) ν r ≤ ddTLevel (K n) ν (rStar n)) :
    Tendsto (fun n ↦ (K n (rStar n) : ℝ) * Real.log ((∑ r, K n r : ℕ) : ℝ) /
        ((∑ r, K n r : ℕ) : ℝ))
      atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hKtot_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  have hlog_div : Tendsto (fun n ↦ Real.log ((∑ r, K n r : ℕ) : ℝ) / d) atTop atTop :=
    (tendsto_log_atTop.comp hKtot_r).atTop_div_const (Nat.cast_pos.mpr (NeZero.pos d))
  have hev_ν : ∀ᶠ n in atTop, ν < ((∑ r, K n r : ℕ) : ℝ) := hKtot_r.eventually_gt_atTop ν
  have hev_2d : ∀ᶠ n in atTop, 2 * d ≤ ∑ r, K n r := hK_lim.eventually_ge_atTop (2 * d)
  have hev_log : ∀ᶠ n in atTop,
      levelTowerBound ν d M d < Real.log ((∑ r, K n r : ℕ) : ℝ) / d :=
    hlog_div.eventually_gt_atTop (levelTowerBound ν d M d)
  obtain ⟨N₀, hN₀⟩ := (hev_ν.and (hev_2d.and hev_log)).exists_forall_of_atTop
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ n hn
  exact (le_max_left M 1).trans (dd_max_level_mul_log_total_div_ge hν0 h1 h2 (hrStar n) h3)

/-- Any maximizing level `rStar n` satisfies `K n (rStar n) → ∞` when `∑ r, K n r → ∞`. -/
theorem tendsto_dd_max_level_atTop {d : ℕ} [NeZero d] {K : ℕ → Fin d → ℕ} {ν : ℝ}
    (hν0 : 0 < ν) (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    {rStar : ℕ → Fin d} (hrStar : ∀ n r, ddTLevel (K n) ν r ≤ ddTLevel (K n) ν (rStar n)) :
    Tendsto (fun n ↦ K n (rStar n)) atTop atTop := by
  have hKtot_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  have hx := tendsto_dd_max_level_mul_log_total_div_atTop hν0 hK_lim hrStar
  have hK_div_log :
      Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ) / Real.log ((∑ r, K n r : ℕ) : ℝ))
        atTop atTop := by
    have hlog_div :
        Tendsto (fun n ↦ Real.log ((∑ r, K n r : ℕ) : ℝ) / ((∑ r, K n r : ℕ) : ℝ))
          atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
        hKtot_r).congr fun n ↦ by simp
    have hinv :
        Tendsto (fun n ↦ (Real.log ((∑ r, K n r : ℕ) : ℝ) / ((∑ r, K n r : ℕ) : ℝ))⁻¹)
          atTop atTop := Tendsto.inv_tendsto_nhdsGT_zero <| by
      rw [nhdsWithin]; refine tendsto_inf.mpr ⟨hlog_div, tendsto_principal.mpr ?_⟩
      filter_upwards [hKtot_r.eventually_gt_atTop 1] with n hn
      exact div_pos (Real.log_pos hn) (zero_lt_one.trans hn)
    exact hinv.congr fun n ↦ by simp [inv_div]
  have hK_r : Tendsto (fun n ↦ (K n (rStar n) : ℝ)) atTop atTop := by
    refine ((hx.atTop_mul_atTop₀ hK_div_log).congr' ?_)
    filter_upwards [hKtot_r.eventually_gt_atTop 1] with n hn
    have hKpos : ((∑ r, K n r : ℕ) : ℝ) ≠ 0 := (zero_lt_one.trans hn).ne'
    have hlogpos : Real.log ((∑ r, K n r : ℕ) : ℝ) ≠ 0 := (Real.log_pos hn).ne'
    field_simp [hKpos, hlogpos]
  exact tendsto_natCast_atTop_iff.mp hK_r

/-- Any maximizing level `rStar n` satisfies
`(K n (rStar n) / ∑ r, K n r) * log (K n (rStar n)) → ∞` when `∑ r, K n r → ∞`. -/
theorem tendsto_dd_max_level_mul_log_div_atTop {d : ℕ} [NeZero d] {K : ℕ → Fin d → ℕ} {ν : ℝ}
    (hν0 : 0 < ν) (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    {rStar : ℕ → Fin d} (hrStar : ∀ n r, ddTLevel (K n) ν r ≤ ddTLevel (K n) ν (rStar n)) :
    Tendsto (fun n ↦ (K n (rStar n) : ℝ) / ((∑ r, K n r : ℕ) : ℝ) * Real.log (K n (rStar n)))
      atTop atTop := by
  have hKtot_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  have hx := tendsto_dd_max_level_mul_log_total_div_atTop hν0 hK_lim hrStar
  have hlog_sqrt : Tendsto
      (fun n ↦ Real.log ((∑ r, K n r : ℕ) : ℝ) / ((∑ r, K n r : ℕ) : ℝ) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
      hKtot_r
  have hev_ge : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * ((K n (rStar n) : ℝ) * Real.log ((∑ r, K n r : ℕ) : ℝ) /
          ((∑ r, K n r : ℕ) : ℝ)) ≤
        (K n (rStar n) : ℝ) / ((∑ r, K n r : ℕ) : ℝ) * Real.log (K n (rStar n)) := by
    filter_upwards [hKtot_r.eventually_gt_atTop 1, hx.eventually_ge_atTop 1,
      hlog_sqrt.eventually (Iic_mem_nhds zero_lt_one)] with n hn1 hxn hsq
    have hKpos : 0 < ((∑ r, K n r : ℕ) : ℝ) := zero_lt_one.trans hn1
    have hlog_pos : 0 < Real.log ((∑ r, K n r : ℕ) : ℝ) := Real.log_pos hn1
    have hsq_le : Real.log ((∑ r, K n r : ℕ) : ℝ) ≤ ((∑ r, K n r : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      (div_le_one (Real.rpow_pos_of_pos hKpos _)).mp hsq
    have hKr_ge : ((∑ r, K n r : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (K n (rStar n) : ℝ) := by
      have h1 : ((∑ r, K n r : ℕ) : ℝ) / Real.log ((∑ r, K n r : ℕ) : ℝ) ≤
          (K n (rStar n) : ℝ) := by
        rw [div_le_iff₀ hlog_pos]; exact (one_le_div hKpos).mp hxn
      have h2 : ((∑ r, K n r : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
          ((∑ r, K n r : ℕ) : ℝ) / ((∑ r, K n r : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hKpos _).ne', ← Real.rpow_add hKpos]
        norm_num
      calc ((∑ r, K n r : ℕ) : ℝ) ^ (1 / 2 : ℝ)
          = ((∑ r, K n r : ℕ) : ℝ) / ((∑ r, K n r : ℕ) : ℝ) ^ (1 / 2 : ℝ) := h2
        _ ≤ ((∑ r, K n r : ℕ) : ℝ) / Real.log ((∑ r, K n r : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hKpos.le hlog_pos hsq_le
        _ ≤ (K n (rStar n) : ℝ) := h1
    have hlog_r_ge : (1 / 2 : ℝ) * Real.log ((∑ r, K n r : ℕ) : ℝ) ≤
        Real.log (K n (rStar n)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hKpos _) hKr_ge
      rwa [Real.log_rpow hKpos] at h1
    calc (1 / 2 : ℝ) * ((K n (rStar n) : ℝ) * Real.log ((∑ r, K n r : ℕ) : ℝ) /
            ((∑ r, K n r : ℕ) : ℝ))
        = (K n (rStar n) : ℝ) / ((∑ r, K n r : ℕ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log ((∑ r, K n r : ℕ) : ℝ)) := by ring
      _ ≤ (K n (rStar n) : ℝ) / ((∑ r, K n r : ℕ) : ℝ) * Real.log (K n (rStar n)) :=
          mul_le_mul_of_nonneg_left hlog_r_ge (div_nonneg (Nat.cast_nonneg _) hKpos.le)
  exact tendsto_atTop_mono' atTop hev_ge ((tendsto_const_nhds (x := (1 / 2 : ℝ))).pos_mul_atTop
    (by norm_num) hx)

/-- `ddTFin (K n) ν → ∞` whenever `ν > 0` and `∑ r, K n r → ∞`. -/
theorem tendsto_ddTFin_atTop {d : ℕ} [NeZero d] {K : ℕ → Fin d → ℕ} {ν : ℝ} (hν0 : 0 < ν)
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop) :
    Tendsto (fun n ↦ ddTFin (K n) ν) atTop atTop := by
  have hKtot_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  let rStar : ℕ → Fin d := fun n ↦ Classical.choose (exists_ddTFin_eq_ddTLevel (K n) ν)
  have hrStar_eq : ∀ n, ddTFin (K n) ν = ddTLevel (K n) ν (rStar n) :=
    fun n ↦ Classical.choose_spec (exists_ddTFin_eq_ddTLevel (K n) ν)
  have hrStar_max : ∀ n r, ddTLevel (K n) ν r ≤ ddTLevel (K n) ν (rStar n) := fun n r ↦ by
    rw [← hrStar_eq n]; exact ddTLevel_le_ddTFin (K n) ν r
  have hKr := tendsto_dd_max_level_atTop hν0 hK_lim hrStar_max
  have hev_ge : ∀ᶠ n in atTop,
      (1 / ν) * ((∑ r, K n r : ℕ) : ℝ) * Real.log (K n (rStar n)) ≤ ddTFin (K n) ν := by
    filter_upwards [hK_lim.eventually_gt_atTop 0, hKtot_r.eventually_gt_atTop ν,
      hKr.eventually_ge_atTop 1] with n hsum0 hνK hKr1
    rw [hrStar_eq n, ddTLevel_def]
    have hpsi_le : ddPsi (K n) ν (rStar n) ≤ 1 := ddPsi_le_one (K n) hν0.le hνK.le _
    have hpsi_pos : 0 < ddPsi (K n) ν (rStar n) := ddPsi_pos (K n) hsum0 hνK _
    have hinv : 1 / ν ≤ 1 / (ν * ddPsi (K n) ν (rStar n)) :=
      one_div_le_one_div_of_le (mul_pos hν0 hpsi_pos) (mul_le_of_le_one_right hν0.le hpsi_le)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)) ?_
    exact Real.log_natCast_nonneg _
  refine tendsto_atTop_mono' atTop hev_ge ?_
  have h1 : Tendsto (fun n ↦ (1 / ν) * ((∑ r, K n r : ℕ) : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (one_div_pos.mpr hν0) hKtot_r
  exact h1.atTop_mul_atTop₀ (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hKr))

end

end Papers.arxiv_2309_07264
