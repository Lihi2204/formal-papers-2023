module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Deng, Andrea R. Nahmod, Haitian Yue,
   "The probabilistic scaling paradigm", arXiv:2308.08411, https://arxiv.org/abs/2308.08411.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08411.Criticality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-High-to-Low Interactions, Gibbs Regularity Margins, and Kinetic Time Scales

Formalization of Sections 3.1.1, 3.2, and 3.3 (`\label{sec:hhl}`, `\label{intro:scalingfig3}`,
`\label{gibbs}`, `\label{intro:scalingfig1}`, `\label{intro:scalingfig2}`, `\label{WTT}`) of
Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic Scaling Paradigm*,
`arXiv:2308.08411`, covering high-high-to-low (`HHL`) critical thresholds $s_{hhl}$, exact
regime comparisons $s_{pr} \ge s_{hhl}$, Gibbs measure derivative margins $\beta$, and wave
turbulence kinetic (Van Hove) time scales $T_{\mathrm{kin}}$.

## Main declarations

* **High-high-to-low (`HHL`) thresholds and comparisons (Section 3.1.1 & Table 1)**:
  `Papers.«arxiv-2308.08411».heatHhlModeExp`, `Papers.«arxiv-2308.08411».heatHhlIterExp`,
  `Papers.«arxiv-2308.08411».heatHhlCritical`, `Papers.«arxiv-2308.08411».waveHhlCountExp`,
  `Papers.«arxiv-2308.08411».waveHhlModeExp`, `Papers.«arxiv-2308.08411».waveHhlIterExp`,
  `Papers.«arxiv-2308.08411».waveHhlCritical`, `Papers.«arxiv-2308.08411».nlsHhlCountExp`,
  `Papers.«arxiv-2308.08411».nlsHhlModeExp`, `Papers.«arxiv-2308.08411».nlsHhlIterExp`,
  `Papers.«arxiv-2308.08411».nlsHhlCritical`,
  `Papers.«arxiv-2308.08411».waveHhlCritical_two_true_le_waveProbCritical_iff`,
  `Papers.«arxiv-2308.08411».waveProbCritical_five_two_lt_waveHhlCritical`,
  `Papers.«arxiv-2308.08411».table1_prob_vs_hhl_summary`.
* **Gibbs measure regularity comparisons and derivative margins (Section 3.2 & Tables 2–3)**:
  `Papers.«arxiv-2308.08411».heatBetaHhh`, `Papers.«arxiv-2308.08411».waveBetaHhh`,
  `Papers.«arxiv-2308.08411».nlsBetaHhh`, `Papers.«arxiv-2308.08411».heatBetaHhl`,
  `Papers.«arxiv-2308.08411».waveBetaHhl`, `Papers.«arxiv-2308.08411».nlsBetaHhl`,
  `Papers.«arxiv-2308.08411».nls_quintic_2d_vs_cubic_3d_gibbs`,
  `Papers.«arxiv-2308.08411».nlw_cubic_3d_gibbs_subcritical`,
  `Papers.«arxiv-2308.08411».table2_gibbs_hhh_margins`,
  `Papers.«arxiv-2308.08411».table3_gibbs_hhl_margins`.
* **Long-time solutions and wave turbulence kinetic time scales (Section 3.3)**:
  `Papers.«arxiv-2308.08411».unrescaledTimeScaleExp`,
  `Papers.«arxiv-2308.08411».kineticTimeScaleExp`,
  `Papers.«arxiv-2308.08411».unrescaledTimeScaleExp_pos_iff`,
  `Papers.«arxiv-2308.08411».kineticTimeScaleExp_gt_two_iff`,
  `Papers.«arxiv-2308.08411».rescaled_dny20_time_eq_kinetic_sub_eps`.

## Source correspondence

* Section 3.1.1 (`\label{sec:hhl}`) and Table 1 (`\label{intro:scalingfig3}`):
  `heatHhlModeExp`, `heatHhlIterExp`, `heatHhlCritical`, `waveHhlCountExp`, `waveHhlModeExp`,
  `waveHhlIterExp`, `waveHhlCritical`, `nlsHhlCountExp`, `nlsHhlModeExp`, `nlsHhlIterExp`,
  `nlsHhlCritical`, `heatHhlCritical_le_heatProbCritical_iff`,
  `waveHhlCritical_le_waveProbCritical_of_three_le_iff`,
  `waveHhlCritical_two_true_le_waveProbCritical_iff`,
  `waveProbCritical_five_two_lt_waveHhlCritical`,
  `nlsHhlCritical_two_true_le_nlsProbCritical_iff`,
  `nlsHhlCritical_le_nlsProbCritical_of_not_modSq_iff`, `table1_prob_vs_hhl_summary`.
* Section 3.2 (`\label{gibbs}`), Table 2 (`\label{intro:scalingfig1}`), and Table 3
  (`\label{intro:scalingfig2}`): `heatBetaHhh`, `waveBetaHhh`, `nlsBetaHhh`, `heatBetaHhl`,
  `waveBetaHhl`, `nlsBetaHhl`, `nls_quintic_2d_vs_cubic_3d_gibbs`,
  `nlw_cubic_3d_gibbs_subcritical`, `table2_gibbs_hhh_margins`, `table3_gibbs_hhl_margins`.
* Section 3.3 (`\label{WTT}`): `unrescaledTimeScaleExp`, `kineticTimeScaleExp`,
  `unrescaledTimeScaleExp_pos_iff`, `kineticTimeScaleExp_gt_two_iff`,
  `rescaled_dny20_time_eq_kinetic_sub_eps`.
-/

@[expose] public section

namespace Papers.arxiv_2308_08411

private lemma neg_mul_sub_lt_zero_iff' {c s s₀ : ℝ} (hc : 0 < c) : -c * (s - s₀) < 0 ↔ s₀ < s :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma neg_mul_sub_eq_zero_iff' {c s s₀ : ℝ} (hc : 0 < c) : -c * (s - s₀) = 0 ↔ s = s₀ :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h, sub_self, mul_zero]⟩

private lemma zero_lt_neg_mul_sub_iff' {c s s₀ : ℝ} (hc : 0 < c) : 0 < -c * (s - s₀) ↔ s < s₀ :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma le_iff_div_le_of_sub_eq {x y a b x₀ den : ℝ} (ha : 0 < a) (hden : 0 < den)
    (hdiff : y - x = (a * x₀ - b) / den) : x ≤ y ↔ b / a ≤ x₀ := by
  have hnonneg : 0 ≤ (a * x₀ - b) / den ↔ 0 ≤ a * x₀ - b :=
    ⟨fun h ↦ by
      have hm := mul_nonneg h (le_of_lt hden)
      rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at hm, fun h ↦ div_nonneg h (le_of_lt hden)⟩
  rw [← sub_nonneg, hdiff, hnonneg, sub_nonneg, div_le_iff₀ ha, mul_comm]

private lemma lt_iff_of_sub_eq_div' {x y num den : ℝ} (hden : 0 < den)
    (hdiff : y - x = num / den) : x < y ↔ 0 < num := by
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hden]

private lemma cast_sub_one_pos' {p : ℕ} (hp : 2 ≤ p) : 0 < (p : ℝ) - 1 := by
  linarith [Nat.ofNat_le_cast (α := ℝ).mpr hp]

private lemma cast_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) :=
  Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)

/-! ### Section 3.1.1 & Table 1: High-high-to-low (`HHL`) interactions -/

/-- Parabolic high-high-to-low (`|k_q| ~ N, |ℓ_q| ~ N^2` into `|k| ~ 1, |ℓ| ~ 1`) mode exponent
from Gaussian square-root cancellation over `heatCountExp d p` summands $N^{-2(\alpha + 2)}$. -/
noncomputable def heatHhlModeExp (d p : ℕ) (α : ℝ) : ℝ :=
  (heatCountExp d p - 2 * (p : ℝ) * (α + 2)) / 2
theorem heatHhlModeExp_def (d p : ℕ) (α : ℝ) :
    heatHhlModeExp d p α = (heatCountExp d p - 2 * (p : ℝ) * (α + 2)) / 2 := rfl

/-- High-high-to-low $C_t^0 C_x^s$ iteration norm exponent $-s p - (d + 2) / 2$ for the stochastic
heat equation. -/
noncomputable def heatHhlIterExp (d p : ℕ) (s : ℝ) : ℝ := -s * (p : ℝ) - ((d : ℝ) + 2) / 2
theorem heatHhlIterExp_def (d p : ℕ) (s : ℝ) :
    heatHhlIterExp d p s = -s * (p : ℝ) - ((d : ℝ) + 2) / 2 := rfl

/-- Symbolic derivation of `heatHhlIterExp` from the parabolic second-iteration sum at
$|k| \sim 1, |\ell| \sim 1$. -/
theorem heatHhlModeExp_eq_iterExp (d p : ℕ) (α : ℝ) :
    heatHhlModeExp d p α = heatHhlIterExp d p (regularityLevel d α) := by
  simp only [heatHhlModeExp, heatCountExp_def, heatHhlIterExp, regularityLevel_def]; ring

/-- High-high-to-low critical regularity $s_{hhl} = -(d + 2) / (2p)$ for the stochastic heat
equation. -/
noncomputable def heatHhlCritical (d p : ℕ) : ℝ := -((d : ℝ) + 2) / (2 * (p : ℝ))
theorem heatHhlCritical_def (d p : ℕ) :
    heatHhlCritical d p = -((d : ℝ) + 2) / (2 * (p : ℝ)) := rfl

theorem heatHhlIterExp_eq_factored {d p : ℕ} (hp : 1 ≤ p) (s : ℝ) :
    heatHhlIterExp d p s = -(p : ℝ) * (s - heatHhlCritical d p) := by
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (cast_pos_of_one_le hp)
  simp only [heatHhlIterExp, heatHhlCritical]; field_simp [hp0]; ring

theorem isSubcriticalExp_heatHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) {s : ℝ} :
    IsSubcriticalExp (heatHhlIterExp d p s) ↔ heatHhlCritical d p < s := by
  rw [isSubcriticalExp_iff, heatHhlIterExp_eq_factored hp]
  exact neg_mul_sub_lt_zero_iff' (cast_pos_of_one_le hp)

theorem isCriticalExp_heatHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) {s : ℝ} :
    IsCriticalExp (heatHhlIterExp d p s) ↔ s = heatHhlCritical d p := by
  rw [isCriticalExp_iff, heatHhlIterExp_eq_factored hp]
  exact neg_mul_sub_eq_zero_iff' (cast_pos_of_one_le hp)

theorem isSupercriticalExp_heatHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) {s : ℝ} :
    IsSupercriticalExp (heatHhlIterExp d p s) ↔ s < heatHhlCritical d p := by
  rw [isSupercriticalExp_iff, heatHhlIterExp_eq_factored hp]
  exact zero_lt_neg_mul_sub_iff' (cast_pos_of_one_le hp)

/-- Fixed-$\Omega$ lattice counting exponent for wave high-high-to-low interactions ($|k_q| \sim N$,
$|k| \sim 1$): $d$ when $p = 2$ and $\mathcal{N}_2(u) = u^2$ (`isSq = true`), and $d(p - 1) - 1$
otherwise. -/
noncomputable def waveHhlCountExp (d p : ℕ) (isSq : Bool) : ℝ :=
  if p = 2 ∧ isSq = true then (d : ℝ) else (d : ℝ) * ((p : ℝ) - 1) - 1
theorem waveHhlCountExp_def (d p : ℕ) (isSq : Bool) :
    waveHhlCountExp d p isSq =
      if p = 2 ∧ isSq = true then (d : ℝ) else (d : ℝ) * ((p : ℝ) - 1) - 1 := rfl

/-- Wave high-high-to-low low-mode amplitude exponent from Gaussian square-root cancellation over
`waveHhlCountExp d p isSq` terms of size $N^{-2(\alpha + 1)}$. -/
noncomputable def waveHhlModeExp (d p : ℕ) (isSq : Bool) (α : ℝ) : ℝ :=
  (waveHhlCountExp d p isSq - 2 * (p : ℝ) * (α + 1)) / 2
theorem waveHhlModeExp_def (d p : ℕ) (isSq : Bool) (α : ℝ) :
    waveHhlModeExp d p isSq α = (waveHhlCountExp d p isSq - 2 * (p : ℝ) * (α + 1)) / 2 := rfl

/-- High-high-to-low $C_t^0 C_x^s$ iteration norm exponent for the nonlinear wave equation:
$-s p - d / 2$ when $p = 2 \land \mathrm{isSq}$, and $-s p - (d + 1) / 2$ otherwise. -/
noncomputable def waveHhlIterExp (d p : ℕ) (isSq : Bool) (s : ℝ) : ℝ :=
  if p = 2 ∧ isSq = true then -s * (p : ℝ) - (d : ℝ) / 2 else -s * (p : ℝ) - ((d : ℝ) + 1) / 2
theorem waveHhlIterExp_def (d p : ℕ) (isSq : Bool) (s : ℝ) :
    waveHhlIterExp d p isSq s =
      if p = 2 ∧ isSq = true then -s * (p : ℝ) - (d : ℝ) / 2
      else -s * (p : ℝ) - ((d : ℝ) + 1) / 2 := rfl

/-- Symbolic derivation of `waveHhlIterExp` from the wave second-iteration sum at $|k| \sim 1$. -/
theorem waveHhlModeExp_eq_iterExp (d p : ℕ) (isSq : Bool) (α : ℝ) :
    waveHhlModeExp d p isSq α = waveHhlIterExp d p isSq (regularityLevel d α) := by
  by_cases h : p = 2 ∧ isSq = true
  · rcases h with ⟨rfl, rfl⟩
    simp only [waveHhlModeExp, waveHhlCountExp, waveHhlIterExp, regularityLevel_def, and_self,
      ↓reduceIte]; norm_num; ring
  · simp only [waveHhlModeExp, waveHhlCountExp, waveHhlIterExp, regularityLevel_def, h, ↓reduceIte]
    ring

/-- High-high-to-low critical regularity $s_{hhl}$ for the nonlinear wave equation:
$-d / (2p)$ when $p = 2 \land \mathrm{isSq}$, and $-(d + 1) / (2p)$ otherwise. -/
noncomputable def waveHhlCritical (d p : ℕ) (isSq : Bool) : ℝ :=
  if p = 2 ∧ isSq = true then -(d : ℝ) / (2 * (p : ℝ)) else -((d : ℝ) + 1) / (2 * (p : ℝ))
theorem waveHhlCritical_def (d p : ℕ) (isSq : Bool) :
    waveHhlCritical d p isSq =
      if p = 2 ∧ isSq = true then -(d : ℝ) / (2 * (p : ℝ))
      else -((d : ℝ) + 1) / (2 * (p : ℝ)) := rfl

theorem waveHhlIterExp_eq_factored {d p : ℕ} (hp : 1 ≤ p) (isSq : Bool) (s : ℝ) :
    waveHhlIterExp d p isSq s = -(p : ℝ) * (s - waveHhlCritical d p isSq) := by
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (cast_pos_of_one_le hp)
  by_cases h : p = 2 ∧ isSq = true
  · rcases h with ⟨rfl, rfl⟩
    simp only [waveHhlIterExp, waveHhlCritical, and_self, ↓reduceIte]; norm_num; ring
  · simp only [waveHhlIterExp, waveHhlCritical, h, ↓reduceIte]; field_simp [hp0]; ring

theorem isSubcriticalExp_waveHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) (isSq : Bool) {s : ℝ} :
    IsSubcriticalExp (waveHhlIterExp d p isSq s) ↔ waveHhlCritical d p isSq < s := by
  rw [isSubcriticalExp_iff, waveHhlIterExp_eq_factored hp]
  exact neg_mul_sub_lt_zero_iff' (cast_pos_of_one_le hp)

theorem isCriticalExp_waveHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) (isSq : Bool) {s : ℝ} :
    IsCriticalExp (waveHhlIterExp d p isSq s) ↔ s = waveHhlCritical d p isSq := by
  rw [isCriticalExp_iff, waveHhlIterExp_eq_factored hp]
  exact neg_mul_sub_eq_zero_iff' (cast_pos_of_one_le hp)

theorem isSupercriticalExp_waveHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) (isSq : Bool) {s : ℝ} :
    IsSupercriticalExp (waveHhlIterExp d p isSq s) ↔ s < waveHhlCritical d p isSq := by
  rw [isSupercriticalExp_iff, waveHhlIterExp_eq_factored hp]
  exact zero_lt_neg_mul_sub_iff' (cast_pos_of_one_le hp)

/-- Fixed-$\Omega$ lattice counting exponent for Schrödinger high-high-to-low interactions
($|k_q| \sim N$, $|k| \sim 1$): $d - 1$ when $p = 2$ and $\mathcal{N}_2(u) = |u|^2$
(`isModSq = true`), and $d(p - 1) - 2$ otherwise. -/
noncomputable def nlsHhlCountExp (d p : ℕ) (isModSq : Bool) : ℝ :=
  if p = 2 ∧ isModSq = true then (d : ℝ) - 1 else (d : ℝ) * ((p : ℝ) - 1) - 2
theorem nlsHhlCountExp_def (d p : ℕ) (isModSq : Bool) :
    nlsHhlCountExp d p isModSq =
      if p = 2 ∧ isModSq = true then (d : ℝ) - 1 else (d : ℝ) * ((p : ℝ) - 1) - 2 := rfl

/-- Schrödinger high-high-to-low low-mode amplitude exponent from Gaussian square-root cancellation
over `nlsHhlCountExp d p isModSq` terms of size $N^{-2(\alpha + 1)}$. -/
noncomputable def nlsHhlModeExp (d p : ℕ) (isModSq : Bool) (α : ℝ) : ℝ :=
  (nlsHhlCountExp d p isModSq - 2 * (p : ℝ) * (α + 1)) / 2
theorem nlsHhlModeExp_def (d p : ℕ) (isModSq : Bool) (α : ℝ) :
    nlsHhlModeExp d p isModSq α = (nlsHhlCountExp d p isModSq - 2 * (p : ℝ) * (α + 1)) / 2 := rfl

/-- High-high-to-low $C_t^0 C_x^s$ iteration norm exponent for the nonlinear Schrödinger equation:
$-s p - (d + 1) / 2$ when $p = 2 \land \mathrm{isModSq}$, and $-s p - (d + 2) / 2$ otherwise. -/
noncomputable def nlsHhlIterExp (d p : ℕ) (isModSq : Bool) (s : ℝ) : ℝ :=
  if p = 2 ∧ isModSq = true then -s * (p : ℝ) - ((d : ℝ) + 1) / 2
  else -s * (p : ℝ) - ((d : ℝ) + 2) / 2
theorem nlsHhlIterExp_def (d p : ℕ) (isModSq : Bool) (s : ℝ) :
    nlsHhlIterExp d p isModSq s =
      if p = 2 ∧ isModSq = true then -s * (p : ℝ) - ((d : ℝ) + 1) / 2
      else -s * (p : ℝ) - ((d : ℝ) + 2) / 2 := rfl

/-- Symbolic derivation of `nlsHhlIterExp` from the Schrödinger second-iteration sum at
$|k| \sim 1$. -/
theorem nlsHhlModeExp_eq_iterExp (d p : ℕ) (isModSq : Bool) (α : ℝ) :
    nlsHhlModeExp d p isModSq α = nlsHhlIterExp d p isModSq (regularityLevel d α) := by
  by_cases h : p = 2 ∧ isModSq = true
  · rcases h with ⟨rfl, rfl⟩
    simp only [nlsHhlModeExp, nlsHhlCountExp, nlsHhlIterExp, regularityLevel_def, and_self,
      ↓reduceIte]
    norm_num; ring
  · simp only [nlsHhlModeExp, nlsHhlCountExp, nlsHhlIterExp, regularityLevel_def, h, ↓reduceIte]
    ring

/-- High-high-to-low critical regularity $s_{hhl}$ for the nonlinear Schrödinger equation:
$-(d + 1) / (2p)$ when $p = 2 \land \mathrm{isModSq}$, and $-(d + 2) / (2p)$ otherwise. -/
noncomputable def nlsHhlCritical (d p : ℕ) (isModSq : Bool) : ℝ :=
  if p = 2 ∧ isModSq = true then -((d : ℝ) + 1) / (2 * (p : ℝ))
  else -((d : ℝ) + 2) / (2 * (p : ℝ))
theorem nlsHhlCritical_def (d p : ℕ) (isModSq : Bool) :
    nlsHhlCritical d p isModSq =
      if p = 2 ∧ isModSq = true then -((d : ℝ) + 1) / (2 * (p : ℝ))
      else -((d : ℝ) + 2) / (2 * (p : ℝ)) := rfl

theorem nlsHhlIterExp_eq_factored {d p : ℕ} (hp : 1 ≤ p) (isModSq : Bool) (s : ℝ) :
    nlsHhlIterExp d p isModSq s = -(p : ℝ) * (s - nlsHhlCritical d p isModSq) := by
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (cast_pos_of_one_le hp)
  by_cases h : p = 2 ∧ isModSq = true
  · rcases h with ⟨rfl, rfl⟩
    simp only [nlsHhlIterExp, nlsHhlCritical, and_self, ↓reduceIte]; norm_num; ring
  · simp only [nlsHhlIterExp, nlsHhlCritical, h, ↓reduceIte]; field_simp [hp0]; ring

theorem isSubcriticalExp_nlsHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) (isModSq : Bool) {s : ℝ} :
    IsSubcriticalExp (nlsHhlIterExp d p isModSq s) ↔ nlsHhlCritical d p isModSq < s := by
  rw [isSubcriticalExp_iff, nlsHhlIterExp_eq_factored hp]
  exact neg_mul_sub_lt_zero_iff' (cast_pos_of_one_le hp)

theorem isCriticalExp_nlsHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) (isModSq : Bool) {s : ℝ} :
    IsCriticalExp (nlsHhlIterExp d p isModSq s) ↔ s = nlsHhlCritical d p isModSq := by
  rw [isCriticalExp_iff, nlsHhlIterExp_eq_factored hp]
  exact neg_mul_sub_eq_zero_iff' (cast_pos_of_one_le hp)

theorem isSupercriticalExp_nlsHhlIterExp_iff {d p : ℕ} (hp : 1 ≤ p) (isModSq : Bool) {s : ℝ} :
    IsSupercriticalExp (nlsHhlIterExp d p isModSq s) ↔ s < nlsHhlCritical d p isModSq := by
  rw [isSupercriticalExp_iff, nlsHhlIterExp_eq_factored hp]
  exact zero_lt_neg_mul_sub_iff' (cast_pos_of_one_le hp)

/-- In dimensions $d \le 2$, the parabolic HHH critical regularity is strictly below the HHL
critical regularity for every $p \ge 2$. -/
theorem heatProbCritical_lt_heatHhlCritical_of_le_two {d p : ℕ} (hd : d ≤ 2) (hp : 2 ≤ p) :
    heatProbCritical p < heatHhlCritical d p := by
  have hd' : (d : ℝ) ≤ 2 := Nat.cast_le.mpr hd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hdiff : heatHhlCritical d p - heatProbCritical p =
      ((2 - (d : ℝ)) * (p : ℝ) + ((d : ℝ) + 2)) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
    simp only [heatHhlCritical, heatProbCritical_def]; field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
  exact (lt_iff_of_sub_eq_div' (by positivity) hdiff).mpr (by nlinarith)

/-- For $d > 2$ and $p \ge 2$, the stochastic heat equation satisfies $s_{hhl} \le s_{pr}$ iff
$(d + 2) / (d - 2) \le p$. -/
theorem heatHhlCritical_le_heatProbCritical_iff {d p : ℕ} (hd : 2 < d) (hp : 2 ≤ p) :
    heatHhlCritical d p ≤ heatProbCritical p ↔ ((d : ℝ) + 2) / ((d : ℝ) - 2) ≤ (p : ℝ) := by
  have hd2 : 0 < (d : ℝ) - 2 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hd]
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hdiff : heatProbCritical p - heatHhlCritical d p =
      (((d : ℝ) - 2) * (p : ℝ) - ((d : ℝ) + 2)) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
    simp only [heatHhlCritical, heatProbCritical_def]; field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
  exact le_iff_div_le_of_sub_eq hd2 (by positivity) hdiff

/-- In dimensions $d \le 2$ with $p \ge 3$, the wave HHH critical regularity is strictly below the
wave HHL critical regularity. -/
theorem waveProbCritical_lt_waveHhlCritical_of_le_two {d p : ℕ}
    (hd : d ≤ 2) (hp : 3 ≤ p) (isSq : Bool) :
    waveProbCritical d p < waveHhlCritical d p isSq := by
  have hp2 : p ≠ 2 := by omega
  have hd' : (d : ℝ) ≤ 2 := Nat.cast_le.mpr hd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' (by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hdiff : waveHhlCritical d p isSq - waveProbCritical d p =
      ((2 - (d : ℝ)) * (p : ℝ) + ((d : ℝ) + 1)) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
    simp only [waveHhlCritical, waveProbCritical_def, hp2, false_and, ↓reduceIte]
    field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
  exact (lt_iff_of_sub_eq_div' (by positivity) hdiff).mpr (by nlinarith)

/-- For $d > 2$ and $p \ge 3$, the nonlinear wave equation satisfies $s_{hhl} \le s_{pr}$ iff
$(d + 1) / (d - 2) \le p$. -/
theorem waveHhlCritical_le_waveProbCritical_of_three_le_iff {d p : ℕ}
    (hd : 2 < d) (hp : 3 ≤ p) (isSq : Bool) :
    waveHhlCritical d p isSq ≤ waveProbCritical d p ↔ ((d : ℝ) + 1) / ((d : ℝ) - 2) ≤ (p : ℝ) := by
  have hp2 : p ≠ 2 := by omega
  have hd2 : 0 < (d : ℝ) - 2 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hd]
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' (by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hdiff : waveProbCritical d p - waveHhlCritical d p isSq =
      (((d : ℝ) - 2) * (p : ℝ) - ((d : ℝ) + 1)) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
    simp only [waveHhlCritical, waveProbCritical_def, hp2, false_and, ↓reduceIte]
    field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
  exact le_iff_div_le_of_sub_eq hd2 (by positivity) hdiff

/-- Sharp dimension characterization for the quadratic wave equation $\mathcal{N}_2(u) = u^2$
(`p = 2`, `isSq = true`) across all $d \in \mathbb{N}$: $s_{hhl} \le s_{pr}$ holds iff $6 \le d$. -/
theorem waveHhlCritical_two_true_le_waveProbCritical_iff (d : ℕ) :
    waveHhlCritical d 2 true ≤ waveProbCritical d 2 ↔ 6 ≤ d := by
  by_cases hd1 : d = 1
  · subst hd1; simp [waveHhlCritical, waveProbCritical_def]; norm_num
  · by_cases hd2 : d = 2
    · subst hd2; simp [waveHhlCritical, waveProbCritical_def]; norm_num
    · simp only [waveHhlCritical, waveProbCritical_def, and_self, ↓reduceIte, true_and, hd1, hd2,
        Nat.cast_ofNat]
      exact ⟨fun h ↦ Nat.ofNat_le_cast (α := ℝ).mp (by linarith),
        fun h ↦ by linarith [Nat.ofNat_le_cast (α := ℝ).mpr h]⟩

/-- Explicit counterexample at $d = 5, p = 2$ for the quadratic wave equation
$\mathcal{N}_2(u) = u^2$: $s_{pr} = -3 / 2 < -5 / 4 = s_{hhl}$ (and at $d = 2, p = 2$:
$s_{pr} = -5 / 4 < -1 / 2 = s_{hhl}$). -/
theorem waveProbCritical_five_two_lt_waveHhlCritical :
    waveProbCritical 5 2 = -(3 / 2 : ℝ) ∧
      waveHhlCritical 5 2 true = -(5 / 4 : ℝ) ∧
      waveProbCritical 5 2 < waveHhlCritical 5 2 true ∧
      waveProbCritical 2 2 = -(5 / 4 : ℝ) ∧
      waveHhlCritical 2 2 true = -(1 / 2 : ℝ) ∧
      waveProbCritical 2 2 < waveHhlCritical 2 2 true := by
  simp only [waveProbCritical_def, waveHhlCritical]; norm_num

/-- In the non-$u^2$ branch (`isSq = false`) at $p = 2$, $s_{hhl} = -(d + 1) / 4 \le s_{pr}$ holds
iff $5 \le d$. -/
theorem waveHhlCritical_two_false_le_waveProbCritical_iff (d : ℕ) :
    waveHhlCritical d 2 false ≤ waveProbCritical d 2 ↔ 5 ≤ d := by
  by_cases hd1 : d = 1
  · subst hd1; simp [waveHhlCritical, waveProbCritical_def]; norm_num
  · by_cases hd2 : d = 2
    · subst hd2; simp [waveHhlCritical, waveProbCritical_def]; norm_num
    · simp only [waveHhlCritical, waveProbCritical_def, Bool.false_eq_true, and_false, ↓reduceIte,
        hd1, hd2, Nat.cast_ofNat]
      exact ⟨fun h ↦ Nat.ofNat_le_cast (α := ℝ).mp (by linarith),
        fun h ↦ by linarith [Nat.ofNat_le_cast (α := ℝ).mpr h]⟩

/-- For the quadratic $|u|^2$ Schrödinger equation (`p = 2`, `isModSq = true`),
$s_{hhl} \le s_{pr}$ holds iff $3 \le d$. -/
theorem nlsHhlCritical_two_true_le_nlsProbCritical_iff (d : ℕ) :
    nlsHhlCritical d 2 true ≤ nlsProbCritical 2 ↔ 3 ≤ d := by
  simp only [nlsHhlCritical, nlsProbCritical_def, and_self, ↓reduceIte, Nat.cast_ofNat]
  exact ⟨fun h ↦ Nat.ofNat_le_cast (α := ℝ).mp (by linarith),
    fun h ↦ by linarith [Nat.ofNat_le_cast (α := ℝ).mpr h]⟩

/-- For the nonlinear Schrödinger equation with $\mathcal{N}_p(u) \ne |u|^2$
(`¬(p = 2 ∧ isModSq = true)`), $d \ge 1$, and $p \ge 2$, $s_{hhl} \le s_{pr}$ holds iff
$(d + 2) / d \le p$. -/
theorem nlsHhlCritical_le_nlsProbCritical_of_not_modSq_iff {d p : ℕ}
    (hd : 1 ≤ d) (hp : 2 ≤ p) {isModSq : Bool} (hnot : ¬(p = 2 ∧ isModSq = true)) :
    nlsHhlCritical d p isModSq ≤ nlsProbCritical p ↔ ((d : ℝ) + 2) / (d : ℝ) ≤ (p : ℝ) := by
  have hd0 : 0 < (d : ℝ) := cast_pos_of_one_le hd
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hdiff : nlsProbCritical p - nlsHhlCritical d p isModSq =
      ((d : ℝ) * (p : ℝ) - ((d : ℝ) + 2)) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
    simp only [nlsHhlCritical, nlsProbCritical_def, hnot, ↓reduceIte]
    field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
  exact le_iff_div_le_of_sub_eq hd0 (by positivity) hdiff

/-- Summary of probabilistic scaling critical thresholds $s_{pr}$ alongside high-high-to-low
critical thresholds $s_{hhl}$ across parabolic, hyperbolic, and dispersive equations. -/
theorem table1_prob_vs_hhl_summary (d p : ℕ) :
    (heatProbCritical p = -2 / ((p : ℝ) - 1) ∧
      heatHhlCritical d p = -((d : ℝ) + 2) / (2 * (p : ℝ))) ∧
    ((3 ≤ d → waveProbCritical d 2 = -(3 / 2 : ℝ)) ∧
      -(3 / 2 : ℝ) < waveProbCritical 1 2 ∧
      -(3 / 2 : ℝ) < waveProbCritical 2 2 ∧
      waveHhlCritical d 2 true = -(d : ℝ) / 4) ∧
    (3 ≤ p →
      waveProbCritical d p = -(3 : ℝ) / (2 * ((p : ℝ) - 1)) ∧
      waveHhlCritical d p false = -((d : ℝ) + 1) / (2 * (p : ℝ))) ∧
    (nlsProbCritical 2 = -1 ∧
      nlsHhlCritical d 2 true = -((d : ℝ) + 1) / 4 ∧
      nlsHhlCritical d 2 false = -((d : ℝ) + 2) / 4) ∧
    (3 ≤ p →
      nlsProbCritical p = -1 / ((p : ℝ) - 1) ∧
      nlsHhlCritical d p false = -((d : ℝ) + 2) / (2 * (p : ℝ))) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun hd ↦ ?_, ?_, ?_, ?_⟩
    · have h1 : d ≠ 1 := by omega
      have h2 : d ≠ 2 := by omega
      simp [waveProbCritical_def, h1, h2]; norm_num
    · simp [waveProbCritical_def]; norm_num
    · simp [waveProbCritical_def]; norm_num
    · simp [waveHhlCritical]; ring
  · intro hp; have hp2 : p ≠ 2 := by omega
    simp [waveProbCritical_def, waveHhlCritical, hp2]
  · simp only [nlsProbCritical_def, nlsHhlCritical, and_self, Bool.false_eq_true, and_false,
      ↓reduceIte]
    norm_num
  · intro hp; have hp2 : p ≠ 2 := by omega
    simp [nlsProbCritical_def, nlsHhlCritical, hp2]

/-! ### Section 3.2 & Tables 2 and 3: Gibbs measure comparison and derivative margins -/

/-- Comparison of 2D quintic NLS ($d = 2, p = 5$) and 3D cubic NLS ($d = 3, p = 3$): both share the
deterministic critical space $H^{1/2}(\mathbb{T}^d)$, whereas relative to the Gibbs measure
($\alpha = 0$), 2D quintic NLS is probabilistically subcritical ($s_{pr} = -1/4 < 0 = s_G$) while
3D cubic NLS is probabilistically critical ($s_{pr} = -1/2 = s_G$). -/
theorem nls_quintic_2d_vs_cubic_3d_gibbs :
    nlsDetCritical 2 5 = 1 / 2 ∧ nlsDetCritical 3 3 = 1 / 2 ∧
      nlsProbCritical 5 = -(1 / 4 : ℝ) ∧ gibbsRegularity 2 = 0 ∧
      nlsProbCritical 5 < gibbsRegularity 2 ∧ IsSubcriticalExp (nlsIterNormExp 2 5 0) ∧
      nlsProbCritical 3 = -(1 / 2 : ℝ) ∧ gibbsRegularity 3 = -(1 / 2 : ℝ) ∧
      nlsProbCritical 3 = gibbsRegularity 3 ∧ IsCriticalExp (nlsIterNormExp 3 3 0) := by
  simp only [nlsDetCritical_def, nlsProbCritical_def, gibbsRegularity_def, isSubcriticalExp_iff,
    isCriticalExp_iff, nlsIterNormExp_def, nlsCountExp_def]; norm_num

/-- Subcriticality of the 3D cubic nonlinear wave equation (hyperbolic $\Phi^4_3$ model) relative
to its Gibbs measure: $s_{pr} = -3 / 4 < -1 / 2 = s_G$. -/
theorem nlw_cubic_3d_gibbs_subcritical :
    waveProbCritical 3 3 = -(3 / 4 : ℝ) ∧ gibbsRegularity 3 = -(1 / 2 : ℝ) ∧
      waveProbCritical 3 3 < gibbsRegularity 3 ∧ IsSubcriticalExp (waveIterNormExp 3 3 0) := by
  simp only [waveProbCritical_def, gibbsRegularity_def, isSubcriticalExp_iff, waveIterNormExp_def,
    waveModeAmplitudeExp_def, waveCountExp_def, regularityLevel_def]; norm_num

/-- Optimal derivative margin $\beta = s_G - s_{pr}$ for Gaussian Gibbs data ($\alpha = 0$) under
high-high-to-high interactions in the stochastic heat equation. -/
noncomputable def heatBetaHhh (d p : ℕ) : ℝ := gibbsRegularity d - heatProbCritical p
theorem heatBetaHhh_def (d p : ℕ) : heatBetaHhh d p = gibbsRegularity d - heatProbCritical p := rfl

/-- Optimal derivative margin $\beta = s_G - s_{pr}$ for Gaussian Gibbs data ($\alpha = 0$) under
high-high-to-high interactions in the nonlinear wave equation. -/
noncomputable def waveBetaHhh (d p : ℕ) : ℝ := gibbsRegularity d - waveProbCritical d p
theorem waveBetaHhh_def (d p : ℕ) :
    waveBetaHhh d p = gibbsRegularity d - waveProbCritical d p := rfl

/-- Optimal derivative margin $\beta = s_G - s_{pr}$ for Gaussian Gibbs data ($\alpha = 0$) under
high-high-to-high interactions in the nonlinear Schrödinger equation. -/
noncomputable def nlsBetaHhh (d p : ℕ) : ℝ := gibbsRegularity d - nlsProbCritical p
theorem nlsBetaHhh_def (d p : ℕ) : nlsBetaHhh d p = gibbsRegularity d - nlsProbCritical p := rfl

/-- Optimal derivative margin $\beta = s_G - s_{hhl}$ for Gaussian Gibbs data ($\alpha = 0$) under
high-high-to-low interactions in the stochastic heat equation. -/
noncomputable def heatBetaHhl (d p : ℕ) : ℝ := gibbsRegularity d - heatHhlCritical d p
theorem heatBetaHhl_def (d p : ℕ) :
    heatBetaHhl d p = gibbsRegularity d - heatHhlCritical d p := rfl

/-- Optimal derivative margin $\beta = s_G - s_{hhl}$ for Gaussian Gibbs data ($\alpha = 0$) under
high-high-to-low interactions in the nonlinear wave equation. -/
noncomputable def waveBetaHhl (d p : ℕ) (isSq : Bool) : ℝ :=
  gibbsRegularity d - waveHhlCritical d p isSq
theorem waveBetaHhl_def (d p : ℕ) (isSq : Bool) :
    waveBetaHhl d p isSq = gibbsRegularity d - waveHhlCritical d p isSq := rfl

/-- Optimal derivative margin $\beta = s_G - s_{hhl}$ for Gaussian Gibbs data ($\alpha = 0$) under
high-high-to-low interactions in the nonlinear Schrödinger equation. -/
noncomputable def nlsBetaHhl (d p : ℕ) (isModSq : Bool) : ℝ :=
  gibbsRegularity d - nlsHhlCritical d p isModSq
theorem nlsBetaHhl_def (d p : ℕ) (isModSq : Bool) :
    nlsBetaHhl d p isModSq = gibbsRegularity d - nlsHhlCritical d p isModSq := rfl

/-- Positivity of the Gibbs derivative margin $\beta$ characterizes probabilistic subcriticality of
the Gaussian free field ($\alpha = 0$) across all three model equations. -/
theorem gibbs_margin_pos_iff_subcritical_at_zero {d p : ℕ} (hp : 2 ≤ p) :
    (0 < heatBetaHhh d p ↔ IsSubcriticalExp (heatIterNormExp d p 0)) ∧
      (0 < waveBetaHhh d p ↔ IsSubcriticalExp (waveIterNormExp d p 0)) ∧
      (0 < nlsBetaHhh d p ↔ IsSubcriticalExp (nlsIterNormExp d p 0)) := by
  rw [heatBetaHhh, waveBetaHhh, nlsBetaHhh, isSubcriticalExp_heatIterNormExp_iff hp,
    isSubcriticalExp_waveIterNormExp_iff hp, isSubcriticalExp_nlsIterNormExp_iff hp,
    regularityLevel_zero]
  exact ⟨sub_pos, sub_pos, sub_pos⟩

/-- Complete symbolic evaluation of the 18 high-high-to-high Gibbs derivative margins
$\beta = s_G - s_{pr}$ for 2D/3D/4D quadratic and cubic Heat, Wave, and Schrödinger equations. -/
theorem table2_gibbs_hhh_margins :
    (heatBetaHhh 2 2 = 2 ∧ heatBetaHhh 2 3 = 1 ∧
      heatBetaHhh 3 2 = 3 / 2 ∧ heatBetaHhh 3 3 = 1 / 2 ∧
      heatBetaHhh 4 2 = 1 ∧ heatBetaHhh 4 3 = 0) ∧
    (waveBetaHhh 2 2 = 5 / 4 ∧ waveBetaHhh 2 3 = 3 / 4 ∧
      waveBetaHhh 3 2 = 1 ∧ waveBetaHhh 3 3 = 1 / 4 ∧
      waveBetaHhh 4 2 = 1 / 2 ∧ waveBetaHhh 4 3 = -(1 / 4 : ℝ)) ∧
    (nlsBetaHhh 2 2 = 1 ∧ nlsBetaHhh 2 3 = 1 / 2 ∧
      nlsBetaHhh 3 2 = 1 / 2 ∧ nlsBetaHhh 3 3 = 0 ∧
      nlsBetaHhh 4 2 = 0 ∧ nlsBetaHhh 4 3 = -(1 / 2 : ℝ)) := by
  simp only [heatBetaHhh, waveBetaHhh, nlsBetaHhh, gibbsRegularity_def, heatProbCritical_def,
    waveProbCritical_def, nlsProbCritical_def]; norm_num

/-- Complete symbolic evaluation of the 18 high-high-to-low Gibbs derivative margins
$\beta = s_G - s_{hhl}$ for 2D/3D/4D quadratic and cubic Heat, Wave with $\mathcal{N}_2(u) = u^2$,
and Schrödinger with $\mathcal{N}_2(u) = |u|^2$. -/
theorem table3_gibbs_hhl_margins :
    (heatBetaHhl 2 2 = 1 ∧ heatBetaHhl 2 3 = 2 / 3 ∧
      heatBetaHhl 3 2 = 3 / 4 ∧ heatBetaHhl 3 3 = 1 / 3 ∧
      heatBetaHhl 4 2 = 1 / 2 ∧ heatBetaHhl 4 3 = 0) ∧
    (waveBetaHhl 2 2 true = 1 / 2 ∧ waveBetaHhl 2 3 false = 1 / 2 ∧
      waveBetaHhl 3 2 true = 1 / 4 ∧ waveBetaHhl 3 3 false = 1 / 6 ∧
      waveBetaHhl 4 2 true = 0 ∧ waveBetaHhl 4 3 false = -(1 / 6 : ℝ)) ∧
    (nlsBetaHhl 2 2 true = 3 / 4 ∧ nlsBetaHhl 2 3 false = 2 / 3 ∧
      nlsBetaHhl 3 2 true = 1 / 2 ∧ nlsBetaHhl 3 3 false = 1 / 3 ∧
      nlsBetaHhl 4 2 true = 1 / 4 ∧ nlsBetaHhl 4 3 false = 0) := by
  simp only [heatBetaHhl, waveBetaHhl, nlsBetaHhl, gibbsRegularity_def, heatHhlCritical,
    waveHhlCritical, nlsHhlCritical]; norm_num

/-! ### Section 3.3: Long-time solutions and wave turbulence kinetic time scale -/

/-- Unrescaled existence time-scale exponent $\beta = (p - 1)(s - s_{pr})$ for $T \sim N^\beta$ on
the unit torus $\mathbb{T}^d$ with frequency-$N$ random data at regularity $s$. -/
noncomputable def unrescaledTimeScaleExp (p : ℕ) (s sPr : ℝ) : ℝ := ((p : ℝ) - 1) * (s - sPr)
theorem unrescaledTimeScaleExp_def (p : ℕ) (s sPr : ℝ) :
    unrescaledTimeScaleExp p s sPr = ((p : ℝ) - 1) * (s - sPr) := rfl

/-- Kinetic (Van Hove) time-scale exponent $2(p - 1)(s - s_{pr}) + 2$ of $T_{\mathrm{kin}}$ in the
wave-turbulence rescaled coordinates (spatial box size $N$, linear dispersion time scale $N^2$). -/
noncomputable def kineticTimeScaleExp (p : ℕ) (s sPr : ℝ) : ℝ := 2 * ((p : ℝ) - 1) * (s - sPr) + 2
theorem kineticTimeScaleExp_def (p : ℕ) (s sPr : ℝ) :
    kineticTimeScaleExp p s sPr = 2 * ((p : ℝ) - 1) * (s - sPr) + 2 := rfl

@[simp, grind =]
theorem kineticTimeScaleExp_sub_two (p : ℕ) (s sPr : ℝ) :
    kineticTimeScaleExp p s sPr - 2 = 2 * unrescaledTimeScaleExp p s sPr := by
  simp only [kineticTimeScaleExp, unrescaledTimeScaleExp]; ring

/-- The unrescaled time-scale exponent equals the negated unit-time second-iteration norm exponent
across parabolic, hyperbolic, and dispersive equations for all $p \ge 2$. -/
theorem unrescaledTimeScaleExp_eq_neg_iterNormExp {d p : ℕ} (hp : 2 ≤ p) (α : ℝ) :
    unrescaledTimeScaleExp p (regularityLevel d α) (heatProbCritical p) =
        -heatIterNormExp d p α ∧
      unrescaledTimeScaleExp p (regularityLevel d α) (waveProbCritical d p) =
        -waveIterNormExp d p α ∧
      unrescaledTimeScaleExp p (regularityLevel d α) (nlsProbCritical p) =
        -nlsIterNormExp d p α := by
  rw [heatIterNormExp_eq_factored hp, waveIterNormExp_eq_factored hp, nlsIterNormExp_eq_factored hp]
  simp only [unrescaledTimeScaleExp]; exact ⟨by ring, by ring, by ring⟩

/-- Long-time existence ($0 < \beta$, i.e. $T = N^\beta \gg 1$) on $\mathbb{T}^d$ corresponds
precisely to probabilistic subcriticality $s > s_{pr}$ for $p \ge 2$. -/
theorem unrescaledTimeScaleExp_pos_iff {p : ℕ} (hp : 2 ≤ p) {s sPr : ℝ} :
    0 < unrescaledTimeScaleExp p s sPr ↔ sPr < s := by
  simp only [unrescaledTimeScaleExp]
  rw [mul_pos_iff_of_pos_left (cast_sub_one_pos' hp), sub_pos]

/-- Unit-order time scale ($\beta = 0$, i.e. $T \sim 1$) on $\mathbb{T}^d$ corresponds precisely to
probabilistic criticality $s = s_{pr}$ for $p \ge 2$. -/
theorem unrescaledTimeScaleExp_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) {s sPr : ℝ} :
    unrescaledTimeScaleExp p s sPr = 0 ↔ s = sPr := by
  simp only [unrescaledTimeScaleExp, mul_eq_zero, ne_of_gt (cast_sub_one_pos' hp), false_or,
    sub_eq_zero]

/-- Short-time existence ($\beta < 0$, i.e. $T = N^\beta \ll 1$) on $\mathbb{T}^d$ corresponds
precisely to probabilistic supercriticality $s < s_{pr}$ for $p \ge 2$. -/
theorem unrescaledTimeScaleExp_neg_iff {p : ℕ} (hp : 2 ≤ p) {s sPr : ℝ} :
    unrescaledTimeScaleExp p s sPr < 0 ↔ s < sPr := by
  simp only [unrescaledTimeScaleExp]
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Optimal decay threshold $\alpha$ required for existence up to a prescribed time scale
$T = N^\beta$ on $\mathbb{T}^d$: $\beta \le (p - 1)(s - s_{pr})$ iff
$\alpha_{pr} + \beta / (p - 1) \le \alpha$. -/
theorem le_unrescaledTimeScaleExp_iff_alpha {d p : ℕ} (hp : 2 ≤ p) {α sPr β : ℝ} :
    β ≤ unrescaledTimeScaleExp p (regularityLevel d α) sPr ↔
      alphaOfRegularity d sPr + β / ((p : ℝ) - 1) ≤ α := by
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  rw [unrescaledTimeScaleExp, ← div_le_iff₀' hp1]
  simp only [regularityLevel_def, alphaOfRegularity_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In kinetic-rescaled coordinates, probabilistic subcriticality $s > s_{pr}$ is equivalent to
$2 < \mathrm{kineticTimeScaleExp}\ p\ s\ s_{pr}$ (i.e. $T_{\mathrm{kin}} \gg N^2$). -/
theorem kineticTimeScaleExp_gt_two_iff {p : ℕ} (hp : 2 ≤ p) {s sPr : ℝ} :
    2 < kineticTimeScaleExp p s sPr ↔ sPr < s := by
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  simp only [kineticTimeScaleExp]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Probabilistic criticality $s = s_{pr}$ is equivalent to
$\mathrm{kineticTimeScaleExp}\ p\ s\ s_{pr} = 2$ (i.e. $T_{\mathrm{kin}} = N^2$ in rescaled
coordinates, or $T_{\mathrm{kin}} = 1$ before the $N^2$ time rescaling). -/
theorem kineticTimeScaleExp_eq_two_iff {p : ℕ} (hp : 2 ≤ p) {s sPr : ℝ} :
    kineticTimeScaleExp p s sPr = 2 ↔ s = sPr := by
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  simp only [kineticTimeScaleExp]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]; ring⟩

/-- Probabilistic supercriticality $s < s_{pr}$ is equivalent to
$\mathrm{kineticTimeScaleExp}\ p\ s\ s_{pr} < 2$ (i.e. $T_{\mathrm{kin}} \ll N^2$ in rescaled
coordinates). -/
theorem kineticTimeScaleExp_lt_two_iff {p : ℕ} (hp : 2 ≤ p) {s sPr : ℝ} :
    kineticTimeScaleExp p s sPr < 2 ↔ s < sPr := by
  have hp1 : 0 < (p : ℝ) - 1 := cast_sub_one_pos' hp
  simp only [kineticTimeScaleExp]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- When $s - s_{pr} = \varepsilon / (p - 1)$ for $p \ge 2$, rescaling the local-wellposedness
existence time $T = N^{(p - 1)(s - s_{pr})}$ by $N^2$ yields exponent
$\mathrm{kineticTimeScaleExp}\ p\ s\ s_{pr} - \varepsilon$, matching
$N^{-\varepsilon} T_{\mathrm{kin}}$. -/
theorem rescaled_dny20_time_eq_kinetic_sub_eps {p : ℕ} (hp : 2 ≤ p) {s sPr ε : ℝ}
    (hε : s - sPr = ε / ((p : ℝ) - 1)) :
    unrescaledTimeScaleExp p s sPr + 2 = kineticTimeScaleExp p s sPr - ε := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos' hp)
  simp only [unrescaledTimeScaleExp, kineticTimeScaleExp, hε]; field_simp [hp1]; ring

end Papers.arxiv_2308_08411

end
