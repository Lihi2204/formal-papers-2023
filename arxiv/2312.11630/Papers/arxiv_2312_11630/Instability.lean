module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Destounis, Valentin Boyanov,
   Rodrigo Panosso Macedo, "Pseudospectrum of de Sitter black holes", arXiv:2312.11630 (v1),
   https://arxiv.org/abs/2312.11630v1, DOI: https://doi.org/10.1103/PhysRevD.109.044023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11630.KleinGordon
public import Papers.arxiv_2312_11630.Pseudospectrum
public import Papers.arxiv_2312_11630.Spacetime
public import Papers.arxiv_2312_11630.WaveOperator

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reissner-Nordström-de Sitter Extremal Limits and Overtaking Instability

Formalization of Sections 3.2 and 3.3 of Destounis, Boyanov, and Panosso Macedo,
"Pseudospectrum of de Sitter black holes" (`arXiv:2312.11630v1`), under standard Lean axioms.

## Main declarations

- `extremalChargeSq`, `extremalChargeSq_pos`, `horizonChargeSq_div_prod_eq`,
  `horizonChargeSq_lt_of_lt`, `chargeSq_lt_extremalChargeSq`, `tendsto_horizonChargeSq_extremal`,
  `exists_near_extremal_rnds`, `exists_near_extremal_rnds_Ico`, `exists_rnds_of_chargeSq_ratio`:
  extremal squared charge `Q_max^2`, strict monotonicity in `rc`, extremal limit `rc → rh⁻`, and
  existence of near-extremal sub-extremal RNdS black hole parameters.
- `exists_rnds_overtaking_params`, `exists_rnds_ps_dominant_params`,
  `exists_rnds_ds_dominant_params`, `overtaking_params_energyNorm_posDef`: existence of exact
  `SubextremalRNdS` parameters with `M = 1`, `Q^2 = 1 / 4`, and `Λ ∈ {3 / 121, 3 / 50, 3 / 500}`
  from Fig. 8 via IVT and `rn_params_unique_of_roots`, with positive-definite `ℓ = 1` energy norm.
- `relModeMigration`, `isFundamentalMode`, `fundamental_mode_no_overtaking_stable`,
  `fundamental_mode_no_overtaking_of_gap`, `overtaking_instability_of_two_modes`,
  `overtaking_instability_of_re_sep`, `overtaking_instability_of_unperturbed_re_sep`:
  relative mode migration distance, least-damped fundamental mode stability under spectral gaps,
  and abstract discontinuous overtaking instability.
- `overtaking_instability_matrix_witness`: explicit `2 × 2` complex matrix realization with
  `spectrum ℂ` and `opPseudospectrum`, demonstrating individual stability of both the purely
  imaginary fundamental mode and the oscillatory overtone alongside a `> 10 ε` overtaking jump.

## Source correspondence

Formalizes Sections 3.2 and 3.3 (`sec:RN-dS`, `sec:destabilization`, Figs. 6–8) of
`arXiv:2312.11630v1` (`dS_pseudospectrum.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11630

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

/-! ## 1. RNdS Extremal Charge Bound and Near-Extremal Regime (Sec. 3.2) -/

section ExtremalCharge

/-- Extremal squared electric charge `Q_max^2` at horizon coincidence `r_c = r_h`. -/
def extremalChargeSq (rh rL : ℝ) : ℝ := horizonChargeSq rh rh rL

/-- Definitional expansion of `extremalChargeSq`. -/
theorem extremalChargeSq_def (rh rL : ℝ) :
    extremalChargeSq rh rL = horizonChargeSq rh rh rL := by rfl

/-- Explicit rational formula for `extremalChargeSq` in `(r_h, r_Λ)`. -/
theorem extremalChargeSq_eq (rh rL : ℝ) :
    extremalChargeSq rh rL =
      rh ^ 2 * rL * (2 * rh + rL) / (3 * rh ^ 2 + 2 * rh * rL + rL ^ 2) := by
  rw [extremalChargeSq_def, horizonChargeSq_def, horizonDenom_def]; ring_nf

/-- For `0 < r_h` and `0 ≤ r_Λ`, `extremalChargeSq r_h r_Λ` is nonnegative. -/
theorem extremalChargeSq_nonneg {rh rL : ℝ} (hrh : 0 < rh) (hrL : 0 ≤ rL) :
    0 ≤ extremalChargeSq rh rL := by
  rw [extremalChargeSq_def, horizonChargeSq_def]
  have hd : 0 < horizonDenom rh rh rL := horizonDenom_pos hrh.le hrh hrL
  positivity

/-- For `0 < r_h` and `0 < r_Λ`, `extremalChargeSq r_h r_Λ` is strictly positive. -/
theorem extremalChargeSq_pos {rh rL : ℝ} (hrh : 0 < rh) (hrL : 0 < rL) :
    0 < extremalChargeSq rh rL := by
  rw [extremalChargeSq_def, horizonChargeSq_def]
  have hd : 0 < horizonDenom rh rh rL := horizonDenom_pos hrh.le hrh hrL.le
  positivity

/-- Rewriting `horizonChargeSq` via `r_h * r_Λ * (1 - (r_h^2 + r_h r_Λ + r_Λ^2) / D)`,
making strict monotonicity in `r_c ≥ 0` manifest. -/
theorem horizonChargeSq_div_prod_eq {rc rh rL : ℝ} (hd : horizonDenom rc rh rL ≠ 0) :
    horizonChargeSq rc rh rL =
      rh * rL * (1 - (rh ^ 2 + rh * rL + rL ^ 2) / horizonDenom rc rh rL) := by
  rw [horizonChargeSq_def]; field_simp [hd]; rw [horizonDenom_def]; ring

/-- Strict monotonicity of `horizonChargeSq rc rh rL` in `rc ≥ 0` when `0 < rh` and `0 < rL`. -/
theorem horizonChargeSq_lt_of_lt {rc₁ rc₂ rh rL : ℝ} (hrh : 0 < rh) (hrL : 0 < rL)
    (hrc₁ : 0 ≤ rc₁) (hlt : rc₁ < rc₂) :
    horizonChargeSq rc₁ rh rL < horizonChargeSq rc₂ rh rL := by
  have hd₁ : 0 < horizonDenom rc₁ rh rL := horizonDenom_pos hrc₁ hrh hrL.le
  have hd₂ : 0 < horizonDenom rc₂ rh rL := horizonDenom_pos (lt_of_le_of_lt hrc₁ hlt).le hrh hrL.le
  have hden_lt : horizonDenom rc₁ rh rL < horizonDenom rc₂ rh rL := by
    have hdiff : horizonDenom rc₂ rh rL - horizonDenom rc₁ rh rL =
        (rc₂ - rc₁) * (rh + rL + rc₁ + rc₂) := by
      rw [horizonDenom_def, horizonDenom_def]; ring
    have hpos : 0 < (rc₂ - rc₁) * (rh + rL + rc₁ + rc₂) := by
      have : 0 < rc₂ - rc₁ := sub_pos.mpr hlt
      have hrc₂ : 0 ≤ rc₂ := hrc₁.trans hlt.le
      positivity
    linarith
  have hfrac_lt : (rh ^ 2 + rh * rL + rL ^ 2) / horizonDenom rc₂ rh rL <
      (rh ^ 2 + rh * rL + rL ^ 2) / horizonDenom rc₁ rh rL :=
    div_lt_div_of_pos_left (by positivity) hd₁ hden_lt
  rw [horizonChargeSq_div_prod_eq hd₁.ne', horizonChargeSq_div_prod_eq hd₂.ne']
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hrh hrL)

/-- Every sub-extremal RNdS spacetime satisfies `Q^2 < Q_max^2(r_h, r_Λ)`. -/
theorem chargeSq_lt_extremalChargeSq (p : SubextremalRNdS) :
    p.chargeSq < extremalChargeSq p.rh p.rL := by
  rw [p.chargeSq_def, p.denom_def, ← horizonDenom_def, ← horizonChargeSq_def, extremalChargeSq_def]
  exact horizonChargeSq_lt_of_lt p.rh_pos p.rL_pos p.rc_nonneg p.rc_lt_rh

private lemma continuousAt_horizonChargeSq {rc rh rL : ℝ} (hrc : 0 ≤ rc) (hrh : 0 < rh)
    (hrL : 0 ≤ rL) : ContinuousAt (fun x ↦ horizonChargeSq x rh rL) rc := by
  have hfun : (fun x ↦ horizonChargeSq x rh rL) = fun x ↦
      rh * rL * x * (rh + rL + x) /
        (rh ^ 2 + rh * rL + rh * x + rL ^ 2 + x ^ 2 + x * rL) :=
    funext fun x ↦ by rw [horizonChargeSq_def, horizonDenom_def]
  rw [hfun]
  have hd : rh ^ 2 + rh * rL + rh * rc + rL ^ 2 + rc ^ 2 + rc * rL ≠ 0 := by
    simpa [horizonDenom_def] using (horizonDenom_pos hrc hrh hrL).ne'
  fun_prop (disch := exact hd)

/-- As `r_c → r_h⁻`, `horizonChargeSq r_c r_h r_Λ` converges to `extremalChargeSq r_h r_Λ`. -/
theorem tendsto_horizonChargeSq_extremal {rh rL : ℝ} (hrh : 0 < rh) (hrL : 0 ≤ rL) :
    Filter.Tendsto (fun rc ↦ horizonChargeSq rc rh rL) (𝓝[<] rh)
      (𝓝 (extremalChargeSq rh rL)) := by
  rw [extremalChargeSq_def]
  exact (continuousAt_horizonChargeSq hrh.le hrh hrL).tendsto.mono_left nhdsWithin_le_nhds

/-- For any `0 < r_h < r_Λ` and any ratio `q < 1`, there exists a sub-extremal RNdS geometry with
`0 < r_c < r_h` whose charge satisfies `q * Q_max^2 < Q^2 < Q_max^2` (covering near-extremal
configurations such as `Q / Q_max = 0.999`). -/
theorem exists_near_extremal_rnds {rh rL q : ℝ} (hrh : 0 < rh) (hrh_rL : rh < rL) (hq : q < 1) :
    ∃ p : SubextremalRNdS,
      p.rh = rh ∧ p.rL = rL ∧ 0 < p.rc ∧ q * extremalChargeSq rh rL < p.chargeSq := by
  have hrL : 0 < rL := lt_trans hrh hrh_rL
  have hextr : 0 < extremalChargeSq rh rL := extremalChargeSq_pos hrh hrL
  have hq_lt : q * extremalChargeSq rh rL < extremalChargeSq rh rL := by nlinarith
  have hev_gt : ∀ᶠ rc in 𝓝[<] rh, q * extremalChargeSq rh rL < horizonChargeSq rc rh rL :=
    (tendsto_horizonChargeSq_extremal hrh hrL.le).eventually (lt_mem_nhds hq_lt)
  have hev_pos : ∀ᶠ rc in 𝓝[<] rh, rc ∈ Set.Ioo 0 rh := Ioo_mem_nhdsLT hrh
  obtain ⟨rc, hrc_ioo, hrc_gt⟩ := (hev_pos.and hev_gt).exists
  refine ⟨⟨rc, rh, rL, hrc_ioo.1.le, hrc_ioo.2, hrh_rL⟩, rfl, rfl, hrc_ioo.1, ?_⟩
  rw [SubextremalRNdS.chargeSq_def, SubextremalRNdS.denom_def, ← horizonDenom_def,
    ← horizonChargeSq_def]
  exact hrc_gt

/-- Monotone interval version of `exists_near_extremal_rnds`: there exists `r_c₀ ∈ (0, r_h)` such
that every `r_c ∈ [r_c₀, r_h)` defines a sub-extremal RNdS spacetime exceeding `q * Q_max^2`. -/
theorem exists_near_extremal_rnds_Ico {rh rL q : ℝ} (hrh : 0 < rh) (hrh_rL : rh < rL)
    (hq : q < 1) :
    ∃ rc₀ ∈ Set.Ioo 0 rh, ∀ rc ∈ Set.Ico rc₀ rh, ∃ p : SubextremalRNdS,
      p.rc = rc ∧ p.rh = rh ∧ p.rL = rL ∧ q * extremalChargeSq rh rL < p.chargeSq := by
  obtain ⟨p₀, hrh0, hrL0, hrc0_pos, hq0⟩ := exists_near_extremal_rnds hrh hrh_rL hq
  have hrL : 0 < rL := lt_trans hrh hrh_rL
  refine ⟨p₀.rc, ⟨hrc0_pos, hrh0 ▸ p₀.rc_lt_rh⟩, fun rc hrc ↦ ?_⟩
  refine ⟨⟨rc, rh, rL, le_trans hrc0_pos.le hrc.1, hrc.2, hrh_rL⟩, rfl, rfl, rfl, ?_⟩
  rw [SubextremalRNdS.chargeSq_def, SubextremalRNdS.denom_def, ← horizonDenom_def,
    ← horizonChargeSq_def]
  rw [SubextremalRNdS.chargeSq_def, SubextremalRNdS.denom_def, ← horizonDenom_def,
    ← horizonChargeSq_def, hrh0, hrL0] at hq0
  rcases eq_or_lt_of_le hrc.1 with rfl | hlt
  · exact hq0
  · exact lt_trans hq0 (horizonChargeSq_lt_of_lt hrh hrL hrc0_pos.le hlt)

/-- Exact realization of any charge ratio `q ∈ (0, 1)` (`Q^2 = q * Q_max^2`) for fixed
`0 < r_h < r_Λ`. -/
theorem exists_rnds_of_chargeSq_ratio {rh rL q : ℝ} (hrh : 0 < rh) (hrh_rL : rh < rL)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ p : SubextremalRNdS,
      p.rh = rh ∧ p.rL = rL ∧ 0 < p.rc ∧ p.chargeSq = q * extremalChargeSq rh rL := by
  have hrL : 0 < rL := lt_trans hrh hrh_rL
  have hcont : ContinuousOn (fun rc ↦ horizonChargeSq rc rh rL) (Set.Icc 0 rh) := fun rc hrc ↦
    (continuousAt_horizonChargeSq hrc.1 hrh hrL.le).continuousWithinAt
  have hextr : 0 < extremalChargeSq rh rL := extremalChargeSq_pos hrh hrL
  have h0 : horizonChargeSq 0 rh rL = 0 := by rw [horizonChargeSq_def]; ring
  have hmem : q * extremalChargeSq rh rL ∈
      Set.Icc (horizonChargeSq 0 rh rL) (horizonChargeSq rh rh rL) := by
    rw [h0, ← extremalChargeSq_def]
    exact ⟨mul_nonneg hq0.le hextr.le, mul_le_of_le_one_left hextr.le hq1.le⟩
  obtain ⟨rc, hrc_icc, hrc_eq⟩ := intermediate_value_Icc hrh.le hcont hmem
  dsimp only at hrc_eq
  have hrc_pos : 0 < rc := lt_of_le_of_ne hrc_icc.1 fun hzero ↦ by
    rw [← hzero, h0] at hrc_eq; linarith [mul_pos hq0 hextr]
  have hrc_lt : rc < rh := lt_of_le_of_ne hrc_icc.2 fun htop ↦ by
    rw [htop, ← extremalChargeSq_def] at hrc_eq; linarith [mul_lt_of_lt_one_left hextr hq1]
  refine ⟨⟨rc, rh, rL, hrc_pos.le, hrc_lt, hrh_rL⟩, rfl, rfl, hrc_pos, ?_⟩
  rw [SubextremalRNdS.chargeSq_def, SubextremalRNdS.denom_def, ← horizonDenom_def,
    ← horizonChargeSq_def]
  exact hrc_eq

private lemma exists_subextremalRNdS_of_paramRedshift {M qsq lamC a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hfa : 0 < paramRedshift M qsq lamC a) (hfb : paramRedshift M qsq lamC b < 0)
    (hfc : 0 < paramRedshift M qsq lamC c) (hfd : paramRedshift M qsq lamC d < 0) :
    ∃ p : SubextremalRNdS, p.mass = M ∧ p.chargeSq = qsq ∧ p.cosmConst = lamC := by
  have hcont : ∀ x y : ℝ, 0 < x → ContinuousOn (paramRedshift M qsq lamC) (Set.Icc x y) := by
    intro x y hx r hr
    have hr_ne : r ≠ 0 := (lt_of_lt_of_le hx hr.1).ne'
    have hfun : paramRedshift M qsq lamC =
        fun z ↦ 1 - 2 * M / z + qsq / z ^ 2 - lamC * z ^ 2 / 3 := paramRedshift_def M qsq lamC
    rw [hfun]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [hr_ne]))
  have hc0 : 0 < c := lt_trans (lt_trans ha hab) hbc
  obtain ⟨rc, hrc_icc, hrc_root⟩ :=
    intermediate_value_Icc' hab.le (hcont a b ha) ⟨hfb.le, hfa.le⟩
  obtain ⟨rh, hrh_icc, hrh_root⟩ :=
    intermediate_value_Icc hbc.le (hcont b c (lt_trans ha hab)) ⟨hfb.le, hfc.le⟩
  obtain ⟨rL, hrL_icc, hrL_root⟩ :=
    intermediate_value_Icc' hcd.le (hcont c d hc0) ⟨hfd.le, hfc.le⟩
  have hrc_pos : 0 < rc := lt_of_lt_of_le ha hrc_icc.1
  have hrc_lt_b : rc < b := lt_of_le_of_ne hrc_icc.2 fun h ↦ by rw [h] at hrc_root; linarith
  have hb_lt_rh : b < rh := lt_of_le_of_ne hrh_icc.1 fun h ↦ by rw [← h] at hrh_root; linarith
  have hrh_lt_c : rh < c := lt_of_le_of_ne hrh_icc.2 fun h ↦ by rw [h] at hrh_root; linarith
  have hc_lt_rL : c < rL := lt_of_le_of_ne hrL_icc.1 fun h ↦ by rw [← h] at hrL_root; linarith
  have hrc_rh : rc < rh := lt_trans hrc_lt_b hb_lt_rh
  have hrh_rL : rh < rL := lt_trans hrh_lt_c hc_lt_rL
  obtain ⟨hM, hq, hlam⟩ :=
    rn_params_unique_of_roots hrc_pos hrc_rh hrh_rL hrc_root hrh_root hrL_root
  refine ⟨⟨rc, rh, rL, hrc_pos.le, hrc_rh, hrh_rL⟩, ?_, ?_, ?_⟩
  · rw [SubextremalRNdS.mass_def, SubextremalRNdS.denom_def, ← horizonDenom_def,
      ← horizonMass_def]; exact hM.symm
  · rw [SubextremalRNdS.chargeSq_def, SubextremalRNdS.denom_def, ← horizonDenom_def,
      ← horizonChargeSq_def]; exact hq.symm
  · rw [SubextremalRNdS.cosmConst_def, SubextremalRNdS.denom_def, ← horizonDenom_def,
      ← horizonCosmConst_def]; exact hlam.symm

/-- Existence of the Fig. 8 overtaking RNdS spacetime parameters (`M = 1`, `Q / M = 1 / 2`,
`Λ M^2 = 3 / 121`). -/
theorem exists_rnds_overtaking_params :
    ∃ p : SubextremalRNdS, p.mass = 1 ∧ p.chargeSq = 1 / 4 ∧ p.cosmConst = 3 / 121 := by
  refine exists_subextremalRNdS_of_paramRedshift (a := 1 / 10) (b := 1 / 2) (c := 3) (d := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
    · rw [paramRedshift_apply]; norm_num

/-- Existence of the Fig. 8 PS-dominant comparison RNdS spacetime parameters (`M = 1`,
`Q / M = 1 / 2`, `Λ M^2 = 3 / 50 = 0.06`). -/
theorem exists_rnds_ps_dominant_params :
    ∃ p : SubextremalRNdS, p.mass = 1 ∧ p.chargeSq = 1 / 4 ∧ p.cosmConst = 3 / 50 := by
  refine exists_subextremalRNdS_of_paramRedshift (a := 1 / 10) (b := 1 / 2) (c := 3) (d := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
    · rw [paramRedshift_apply]; norm_num

/-- Existence of the Fig. 8 dS-dominant comparison RNdS spacetime parameters (`M = 1`,
`Q / M = 1 / 2`, `Λ M^2 = 3 / 500 = 0.006`). -/
theorem exists_rnds_ds_dominant_params :
    ∃ p : SubextremalRNdS, p.mass = 1 ∧ p.chargeSq = 1 / 4 ∧ p.cosmConst = 3 / 500 := by
  refine exists_subextremalRNdS_of_paramRedshift (a := 1 / 10) (b := 1 / 2) (c := 3) (d := 30)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
    · rw [paramRedshift_apply]; norm_num

/-- For the Fig. 8 overtaking RNdS parameters (`M = 1`, `Q / M = 1 / 2`, `Λ M^2 = 3 / 121`) and
angular number `ℓ = 1`, `energyNormSq p p.rh 1` is positive-definite on regular states, ensuring
that normalized perturbation magnitudes `ε` are well-defined. -/
theorem overtaking_params_energyNorm_posDef :
    ∃ p : SubextremalRNdS,
      p.mass = 1 ∧ p.chargeSq = 1 / 4 ∧ p.cosmConst = 3 / 121 ∧
        (∀ u : (ℝ → ℂ) × (ℝ → ℂ), 0 ≤ energyNormSq p p.rh 1 u) ∧
        ∀ u : (ℝ → ℂ) × (ℝ → ℂ),
          ContinuousOn u.1 (Set.Icc p.chiL 1) →
          ContinuousOn (deriv u.1) (Set.Icc p.chiL 1) →
          ContinuousOn u.2 (Set.Icc p.chiL 1) →
          (energyNormSq p p.rh 1 u = 0 ↔
            ∀ χ ∈ Set.Icc p.chiL 1, u.1 χ = 0 ∧ u.2 χ = 0) := by
  obtain ⟨p, hM, hq, hlam⟩ := exists_rnds_overtaking_params
  exact ⟨p, hM, hq, hlam,
    fun u ↦ energyNormSq_nonneg_of_ell_pos p p.rh_pos le_rfl u,
    fun u h1 h1' h2 ↦ energyNormSq_eq_zero_iff_of_ell_pos p p.rh_pos le_rfl h1 h1' h2⟩

end ExtremalCharge

/-! ## 2. Relative Mode Migration and Overtaking Instability (Sec. 3.3) -/

section ModeStability

/-- Relative frequency migration `Δω^{(ε)} = |ω₀ - ω_ε| / |ω₀|` of a perturbed mode. -/
def relModeMigration (ω₀ ω_eps : ℂ) : ℝ := ‖ω₀ - ω_eps‖ / ‖ω₀‖

/-- Definitional expansion of `relModeMigration`. -/
theorem relModeMigration_def (ω₀ ω_eps : ℂ) :
    relModeMigration ω₀ ω_eps = ‖ω₀ - ω_eps‖ / ‖ω₀‖ := by rfl

/-- `relModeMigration` is always nonnegative. -/
theorem relModeMigration_nonneg (ω₀ ω_eps : ℂ) : 0 ≤ relModeMigration ω₀ ω_eps := by
  rw [relModeMigration_def]; positivity

/-- Zero perturbation leaves zero relative mode migration. -/
@[simp]
theorem relModeMigration_self (ω₀ : ℂ) : relModeMigration ω₀ ω₀ = 0 := by
  rw [relModeMigration_def, sub_self, norm_zero, zero_div]

/-- For nonzero `ω₀`, `relModeMigration ω₀ ω_eps ≤ ε ↔ ‖ω₀ - ω_eps‖ ≤ ε * ‖ω₀‖`. -/
theorem relModeMigration_le_iff {ω₀ ω_eps : ℂ} (hω₀ : ω₀ ≠ 0) {ε : ℝ} :
    relModeMigration ω₀ ω_eps ≤ ε ↔ ‖ω₀ - ω_eps‖ ≤ ε * ‖ω₀‖ := by
  rw [relModeMigration_def, div_le_iff₀ (norm_pos_iff.mpr hω₀)]

/-- For nonzero `ω₀`, `ε < relModeMigration ω₀ ω_eps ↔ ε * ‖ω₀‖ < ‖ω₀ - ω_eps‖`. -/
theorem lt_relModeMigration_iff {ω₀ ω_eps : ℂ} (hω₀ : ω₀ ≠ 0) {ε : ℝ} :
    ε < relModeMigration ω₀ ω_eps ↔ ε * ‖ω₀‖ < ‖ω₀ - ω_eps‖ := by
  rw [relModeMigration_def, lt_div_iff₀ (norm_pos_iff.mpr hω₀)]

/-- Fundamental (longest-lived / least-damped) mode of a spectrum `S`: for `e^{i ω τ}` time
dependence, the mode in `S` with minimal imaginary part. -/
def isFundamentalMode (ω₀ : ℂ) (S : Set ℂ) : Prop := ω₀ ∈ S ∧ ∀ ω ∈ S, ω₀.im ≤ ω.im

/-- Definitional expansion of `isFundamentalMode`. -/
theorem isFundamentalMode_def :
    isFundamentalMode = fun ω₀ S ↦ ω₀ ∈ S ∧ ∀ ω ∈ S, ω₀.im ≤ ω.im := by rfl

/-- Membership characterization for `isFundamentalMode`. -/
@[simp, grind =]
theorem isFundamentalMode_iff (ω₀ : ℂ) (S : Set ℂ) :
    isFundamentalMode ω₀ S ↔ ω₀ ∈ S ∧ ∀ ω ∈ S, ω₀.im ≤ ω.im := by rfl

/-- Spectral stability without overtaking: if `ω₀ ∈ S₀` (`ω₀ ≠ 0`) is separated in imaginary part
from all other modes `ω ∈ S₀` by more than `ε * (‖ω₀‖ + ‖ω‖)` and every mode migrates by at
most `ε * ‖ω‖`, then `branch ω₀` remains fundamental in `branch '' S₀` with
`relModeMigration ω₀ (branch ω₀) ≤ ε`. -/
theorem fundamental_mode_no_overtaking_stable {S₀ : Set ℂ} {ω₀ : ℂ} (branch : ℂ → ℂ) {ε : ℝ}
    (hω₀_mem : ω₀ ∈ S₀) (hε : 0 ≤ ε) (hω₀ : ‖ω₀‖ ≠ 0)
    (hmig : ∀ ω ∈ S₀, ‖ω - branch ω‖ ≤ ε * ‖ω‖)
    (hsep : ∀ ω ∈ S₀, ω ≠ ω₀ → ε * (‖ω₀‖ + ‖ω‖) < ω.im - ω₀.im) :
    isFundamentalMode ω₀ S₀ ∧
      isFundamentalMode (branch ω₀) (branch '' S₀) ∧
      relModeMigration ω₀ (branch ω₀) ≤ ε := by
  have hω₀_ne : ω₀ ≠ 0 := norm_ne_zero_iff.mp hω₀
  have hinit : isFundamentalMode ω₀ S₀ := by
    refine ⟨hω₀_mem, fun ω hω ↦ ?_⟩
    rcases eq_or_ne ω ω₀ with rfl | hne
    · exact le_rfl
    · have : 0 ≤ ε * (‖ω₀‖ + ‖ω‖) := mul_nonneg hε (by positivity); linarith [hsep ω hω hne]
  have hstab : relModeMigration ω₀ (branch ω₀) ≤ ε :=
    (relModeMigration_le_iff hω₀_ne).mpr (hmig ω₀ hω₀_mem)
  refine ⟨hinit, ⟨Set.mem_image_of_mem branch hω₀_mem, fun μ hμ ↦ ?_⟩, hstab⟩
  rcases hμ with ⟨ω, hω, rfl⟩
  rcases eq_or_ne ω ω₀ with rfl | hne
  · exact le_rfl
  · have h0 : (branch ω₀).im - ω₀.im ≤ ε * ‖ω₀‖ := by
      have him := Complex.abs_im_le_norm (branch ω₀ - ω₀)
      rw [Complex.sub_im] at him
      have hbd : ‖branch ω₀ - ω₀‖ ≤ ε * ‖ω₀‖ := by
        simpa only [norm_sub_rev] using hmig ω₀ hω₀_mem
      linarith [(abs_le.mp him).2]
    have h1 : ω.im - (branch ω).im ≤ ε * ‖ω‖ := by
      have him := Complex.abs_im_le_norm (ω - branch ω)
      rw [Complex.sub_im] at him
      linarith [(abs_le.mp him).2, hmig ω hω]
    linarith [hsep ω hω hne]

/-- Gap-parameterized version of `fundamental_mode_no_overtaking_stable`: a uniform spectral gap
`δ` separating `ω₀.im` from all overtones exceeds `ε * (‖ω₀‖ + ‖ω‖)` and prevents overtaking. -/
theorem fundamental_mode_no_overtaking_of_gap {S₀ : Set ℂ} {ω₀ : ℂ} (branch : ℂ → ℂ) {ε δ : ℝ}
    (hω₀_mem : ω₀ ∈ S₀) (hε : 0 ≤ ε) (hω₀ : ‖ω₀‖ ≠ 0)
    (hgap : ∀ ω ∈ S₀, ω ≠ ω₀ → ω₀.im + δ ≤ ω.im)
    (hmig : ∀ ω ∈ S₀, ‖ω - branch ω‖ ≤ ε * ‖ω‖)
    (hbound : ∀ ω ∈ S₀, ω ≠ ω₀ → ε * (‖ω₀‖ + ‖ω‖) < δ) :
    isFundamentalMode ω₀ S₀ ∧
      isFundamentalMode (branch ω₀) (branch '' S₀) ∧
      relModeMigration ω₀ (branch ω₀) ≤ ε :=
  fundamental_mode_no_overtaking_stable branch hω₀_mem hε hω₀ hmig fun ω hω hne ↦ by
    linarith [hgap ω hω hne, hbound ω hω hne]

/-- Abstract overtaking instability of two modes: even when both `ω₀` and `ω₁` individually satisfy
spectral stability (`relModeMigration ≤ ε`), if `ω₁_eps` overtakes `ω₀_eps` in imaginary part while
staying distant (`ε * ‖ω₀‖ < ‖ω₀ - ω₁_eps‖`), then `ω₁_eps` becomes fundamental in
`{ω₀_eps, ω₁_eps}`, the gap satisfies `ω₁.im - ω₀.im < ε * (‖ω₀‖ + ‖ω₁‖)`, and
`ε < relModeMigration ω₀ ω₁_eps`. -/
theorem overtaking_instability_of_two_modes {ω₀ ω₁ ω₀_eps ω₁_eps : ℂ} {ε : ℝ}
    (hω₀ : ω₀ ≠ 0) (hω₁ : ω₁ ≠ 0) (hinit : ω₀.im < ω₁.im) (hfinal : ω₁_eps.im < ω₀_eps.im)
    (hstab₀ : relModeMigration ω₀ ω₀_eps ≤ ε) (hstab₁ : relModeMigration ω₁ ω₁_eps ≤ ε)
    (hjump : ε * ‖ω₀‖ < ‖ω₀ - ω₁_eps‖) :
    isFundamentalMode ω₀ {ω₀, ω₁} ∧ isFundamentalMode ω₁_eps {ω₀_eps, ω₁_eps} ∧
      ω₁.im - ω₀.im < ε * (‖ω₀‖ + ‖ω₁‖) ∧ 0 < ε ∧ ε < relModeMigration ω₀ ω₁_eps := by
  have hfund₀ : isFundamentalMode ω₀ {ω₀, ω₁} :=
    ⟨by simp, fun ω hω ↦ by rcases hω with rfl | rfl <;> linarith⟩
  have hfund₁ : isFundamentalMode ω₁_eps {ω₀_eps, ω₁_eps} :=
    ⟨by simp, fun ω hω ↦ by rcases hω with rfl | rfl <;> linarith⟩
  have hm₀ : ω₀_eps.im - ω₀.im ≤ ε * ‖ω₀‖ := by
    have him := Complex.abs_im_le_norm (ω₀_eps - ω₀); rw [Complex.sub_im] at him
    have hnorm : ‖ω₀_eps - ω₀‖ ≤ ε * ‖ω₀‖ := by
      simpa only [norm_sub_rev] using (relModeMigration_le_iff hω₀).mp hstab₀
    linarith [(abs_le.mp him).2]
  have hm₁ : ω₁.im - ω₁_eps.im ≤ ε * ‖ω₁‖ := by
    have him := Complex.abs_im_le_norm (ω₁ - ω₁_eps); rw [Complex.sub_im] at him
    linarith [(abs_le.mp him).2, (relModeMigration_le_iff hω₁).mp hstab₁]
  have hgap : ω₁.im - ω₀.im < ε * (‖ω₀‖ + ‖ω₁‖) := by linarith
  have hε_pos : 0 < ε :=
    pos_of_mul_pos_left (show 0 < ε * (‖ω₀‖ + ‖ω₁‖) by linarith) (by positivity)
  exact ⟨hfund₀, hfund₁, hgap, hε_pos, (lt_relModeMigration_iff hω₀).mpr hjump⟩

/-- Real-part separation criterion for overtaking instability: `ε * ‖ω₀‖ < |ω₀.re - ω₁_eps.re|`
automatically guarantees `ε < relModeMigration ω₀ ω₁_eps`. -/
theorem overtaking_instability_of_re_sep {ω₀ ω₁ ω₀_eps ω₁_eps : ℂ} {ε : ℝ}
    (hω₀ : ω₀ ≠ 0) (hω₁ : ω₁ ≠ 0) (hinit : ω₀.im < ω₁.im) (hfinal : ω₁_eps.im < ω₀_eps.im)
    (hstab₀ : relModeMigration ω₀ ω₀_eps ≤ ε) (hstab₁ : relModeMigration ω₁ ω₁_eps ≤ ε)
    (hre : ε * ‖ω₀‖ < |ω₀.re - ω₁_eps.re|) :
    isFundamentalMode ω₀ {ω₀, ω₁} ∧ isFundamentalMode ω₁_eps {ω₀_eps, ω₁_eps} ∧
      ω₁.im - ω₀.im < ε * (‖ω₀‖ + ‖ω₁‖) ∧ 0 < ε ∧ ε < relModeMigration ω₀ ω₁_eps :=
  overtaking_instability_of_two_modes hω₀ hω₁ hinit hfinal hstab₀ hstab₁
    (lt_of_lt_of_le hre (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ω₀ - ω₁_eps)))

/-- Unperturbed real-part separation criterion: when an oscillatory overtone `ω₁` is separated from
`ω₀` in real part by more than `ε * (‖ω₀‖ + ‖ω₁‖)`, individual stability of `ω₁` forces
overtaking to yield a discontinuous migration `ε < relModeMigration ω₀ ω₁_eps`. -/
theorem overtaking_instability_of_unperturbed_re_sep {ω₀ ω₁ ω₀_eps ω₁_eps : ℂ} {ε : ℝ}
    (hω₀ : ω₀ ≠ 0) (hω₁ : ω₁ ≠ 0) (hinit : ω₀.im < ω₁.im) (hfinal : ω₁_eps.im < ω₀_eps.im)
    (hstab₀ : relModeMigration ω₀ ω₀_eps ≤ ε) (hstab₁ : relModeMigration ω₁ ω₁_eps ≤ ε)
    (hre₀ : ε * (‖ω₀‖ + ‖ω₁‖) < |ω₀.re - ω₁.re|) :
    isFundamentalMode ω₀ {ω₀, ω₁} ∧ isFundamentalMode ω₁_eps {ω₀_eps, ω₁_eps} ∧
      ω₁.im - ω₀.im < ε * (‖ω₀‖ + ‖ω₁‖) ∧ 0 < ε ∧ ε < relModeMigration ω₀ ω₁_eps := by
  have hm₁ : |ω₁.re - ω₁_eps.re| ≤ ε * ‖ω₁‖ :=
    le_trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ω₁ - ω₁_eps))
      ((relModeMigration_le_iff hω₁).mp hstab₁)
  have htri : |ω₀.re - ω₁.re| ≤ |ω₀.re - ω₁_eps.re| + |ω₁.re - ω₁_eps.re| := by
    have hsplit : ω₀.re - ω₁.re = (ω₀.re - ω₁_eps.re) - (ω₁.re - ω₁_eps.re) := by ring
    rw [hsplit]; exact abs_sub _ _
  exact overtaking_instability_of_re_sep hω₀ hω₁ hinit hfinal hstab₀ hstab₁ (by linarith)

private lemma spectrum_diagonal_fin_two (d : Fin 2 → ℂ) :
    spectrum ℂ (Matrix.diagonal d) = {d 0, d 1} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_diagonal,
    Polynomial.eval_prod, Fin.prod_univ_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit `2 × 2` complex matrix witness of discontinuous overtaking instability (Sec. 3.3,
Fig. 8): a purely imaginary fundamental dS mode `ω₀ = i` and a nearby oscillatory photon-sphere
overtone `ω₁ = 10 + 1.001 i` (gap `10⁻³`) undergo a normalized perturbation `ε = 1 / 10`
(`‖E‖ ≤ 1`). Both modes remain individually stable (`relModeMigration ≤ ε`), both perturbed
modes lie in `opPseudospectrum A₀ (1 / 9)`, yet `ω₁(ε)` overtakes `ω₀(ε)` with
`10 * ε < relModeMigration`. -/
theorem overtaking_instability_matrix_witness :
    let ω₀ : ℂ := Complex.I
    let ω₁ : ℂ := (10 : ℂ) + (1001 / 1000 : ℝ) • Complex.I
    let ω₀_eps : ℂ := Complex.I
    let ω₁_eps : ℂ := (10 : ℂ) + (901 / 1000 : ℝ) • Complex.I
    let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![ω₀, ω₁]
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, -Complex.I]
    let ε : ℝ := 1 / 10
    ‖E‖ ≤ 1 ∧
      isFundamentalMode ω₀ (spectrum ℂ A₀) ∧
      ω₁ ∈ spectrum ℂ A₀ ∧
      ω₀_eps ∈ spectrum ℂ (A₀ + (ε : ℂ) • E) ∧
      ω₁_eps ∈ spectrum ℂ (A₀ + (ε : ℂ) • E) ∧
      ω₀_eps ∈ opPseudospectrum A₀ (1 / 9) ∧
      ω₁_eps ∈ opPseudospectrum A₀ (1 / 9) ∧
      relModeMigration ω₀ ω₀_eps = 0 ∧
      relModeMigration ω₀ ω₀_eps ≤ ε ∧
      relModeMigration ω₁ ω₁_eps ≤ ε ∧
      isFundamentalMode ω₁_eps (spectrum ℂ (A₀ + (ε : ℂ) • E)) ∧
      10 * ε < relModeMigration ω₀ ω₁_eps := by
  intro ω₀ ω₁ ω₀_eps ω₁_eps A₀ E ε
  have hE : ‖E‖ ≤ 1 := by
    rw [show E = Matrix.diagonal ![0, -Complex.I] from rfl, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> simp
  have hpert : A₀ + (ε : ℂ) • E = Matrix.diagonal ![ω₀_eps, ω₁_eps] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₀, E, ε, ω₀, ω₁, ω₀_eps, ω₁_eps, Complex.real_smul]; ring
  have hspec0 : spectrum ℂ A₀ = {ω₀, ω₁} := spectrum_diagonal_fin_two ![ω₀, ω₁]
  have hspec1 : spectrum ℂ (A₀ + (ε : ℂ) • E) = {ω₀_eps, ω₁_eps} := by
    rw [hpert]; exact spectrum_diagonal_fin_two ![ω₀_eps, ω₁_eps]
  have hω₀_ne : ω₀ ≠ 0 := Complex.I_ne_zero
  have hω₁_ne : ω₁ ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp [ω₁, Complex.real_smul] at hre
  have hω₀_norm : ‖ω₀‖ = 1 := by simp [ω₀]
  have hω₁_norm : 10 ≤ ‖ω₁‖ := by
    have hre : ω₁.re = 10 := by simp [ω₁, Complex.real_smul]
    linarith [Complex.re_le_norm ω₁]
  have hinit : ω₀.im < ω₁.im := by simp [ω₀, ω₁, Complex.real_smul]; norm_num
  have hfinal : ω₁_eps.im < ω₀_eps.im := by simp [ω₀_eps, ω₁_eps, Complex.real_smul]; norm_num
  have hstab₀_eq : relModeMigration ω₀ ω₀_eps = 0 := by simp [ω₀, ω₀_eps]
  have hstab₀ : relModeMigration ω₀ ω₀_eps ≤ ε := by rw [hstab₀_eq]; norm_num [ε]
  have hstab₁ : relModeMigration ω₁ ω₁_eps ≤ ε := by
    rw [relModeMigration_le_iff hω₁_ne]
    have hdiff : ω₁ - ω₁_eps = ((1 / 10 : ℝ) : ℂ) * Complex.I := by
      simp only [ω₁, ω₁_eps, Complex.real_smul]; push_cast; ring
    have hndiff : ‖ω₁ - ω₁_eps‖ = 1 / 10 := by
      rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by norm_num)]
    rw [hndiff]
    nlinarith [hω₁_norm, show ε = 1 / 10 from rfl]
  have hre : 10 * ε * ‖ω₀‖ < |ω₀.re - ω₁_eps.re| := by
    have h0re : ω₀.re = 0 := by simp [ω₀]
    have h1re : ω₁_eps.re = 10 := by simp [ω₁_eps, Complex.real_smul]
    rw [h0re, h1re, hω₀_norm]; norm_num [ε]
  have hjump : 10 * ε * ‖ω₀‖ < ‖ω₀ - ω₁_eps‖ :=
    lt_of_lt_of_le hre (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ω₀ - ω₁_eps))
  have hmem₀ : ω₀_eps ∈ spectrum ℂ (A₀ + (ε : ℂ) • E) := by rw [hspec1]; simp
  have hmem₁ : ω₁_eps ∈ spectrum ℂ (A₀ + (ε : ℂ) • E) := by rw [hspec1]; simp
  have hps₀ : ω₀_eps ∈ opPseudospectrum A₀ (1 / 9) :=
    mem_opPseudospectrum_of_perturbation_lt (by norm_num [ε]) (by norm_num [ε]) hE hmem₀
  have hps₁ : ω₁_eps ∈ opPseudospectrum A₀ (1 / 9) :=
    mem_opPseudospectrum_of_perturbation_lt (by norm_num [ε]) (by norm_num [ε]) hE hmem₁
  have hmain := overtaking_instability_of_two_modes hω₀_ne hω₁_ne hinit hfinal hstab₀ hstab₁
    (by nlinarith [hjump, hω₀_norm])
  have hten : 10 * ε < relModeMigration ω₀ ω₁_eps := (lt_relModeMigration_iff hω₀_ne).mpr hjump
  refine ⟨hE, ?_, ?_, hmem₀, hmem₁, hps₀, hps₁, hstab₀_eq, hstab₀, hstab₁, ?_, hten⟩
  · rw [hspec0]; exact hmain.1
  · rw [hspec0]; simp
  · rw [hspec1]; exact hmain.2.1

end ModeStability

end Papers.arxiv_2312_11630
