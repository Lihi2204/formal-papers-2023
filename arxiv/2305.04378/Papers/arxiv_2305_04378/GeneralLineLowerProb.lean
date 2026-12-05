module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_04378.GeneralLineLowerCore
public import Papers.arxiv_2305_04378.GeneralLineUpperCore

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# General Line-Growth Lower Bounds: Exponents, FKG Wrappers, and Density Bridges

Algebraic exponent identities, saturation-locality and horizontal-witness transfers, reusable
FKG-to-`PowerUpper` step wrappers, and periodic-density-to-hitting-time bridges shared by
`GeneralLineLower` and `PerturbedLine` under standard Lean axioms.

## Main declarations

- Exponent definitions and optimization bounds: `asymLowerBeta`, `asymLowerAlpha`,
  `asymLowerBetaPrime`, `asymLowerAlphaPrime`, `symLowerAlpha`, `symLowerAlphaPrime`.
- Saturation locality and horizontal witnesses: `notMem_lineLowerVertSat_of_subset`,
  `notMem_lineLowerHorizSat_of_subset`, `exists_horiz_sat_witness_bounded`.
- Reusable FKG and `PowerUpper` wrappers: `powerUpper_zero_natCast`,
  `powerUpper_of_isLittleO_natCast`, `powerUpper_fkg_vert_step`, `powerUpper_fkg_horiz_step`.
- Density and lower-power bridges: `periodic_density_tendsto_zero_of_fixed_and_counts`,
  `stochGe_rpow_of_periodic_density_range`, `isLowerPower_of_sym_periodic_density`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- Sections 7.2–7.4 (`\label{sec-line-asym-lower}`, lines 2234–2455).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

/-! ### 1. Exponent formulas and algebraic optimization bounds -/

section Exponents

/-- Vertical clump upper-power exponent $\beta(m) = m (-s / r) + \gamma$ in the asymmetric case
($2 \le s < r$). -/
noncomputable def asymLowerBeta (r s m : ℕ) : ℝ :=
  (m : ℝ) * (-((s : ℝ) / (r : ℝ))) + asymLineGamma r s

theorem asymLowerBeta_def (r s m : ℕ) :
    asymLowerBeta r s m = (m : ℝ) * (-((s : ℝ) / (r : ℝ))) + asymLineGamma r s := by rfl

/-- Horizontal clump upper-power exponent $\alpha(m) = m (s / r - 2) + \gamma$ in the asymmetric
case ($2 \le s < r$). -/
noncomputable def asymLowerAlpha (r s m : ℕ) : ℝ :=
  (m : ℝ) * ((s : ℝ) / (r : ℝ) - 2) + asymLineGamma r s

theorem asymLowerAlpha_def (r s m : ℕ) :
    asymLowerAlpha r s m = (m : ℝ) * ((s : ℝ) / (r : ℝ) - 2) + asymLineGamma r s := by rfl

/-- Incremental vertical clump exponent
$\beta'(\ell, m) = \beta(m) + (\ell - 1)(s / r - 1)$. -/
noncomputable def asymLowerBetaPrime (r s ℓ m : ℕ) : ℝ :=
  asymLowerBeta r s m + ((ℓ : ℝ) - 1) * ((s : ℝ) / (r : ℝ) - 1)

theorem asymLowerBetaPrime_def (r s ℓ m : ℕ) :
    asymLowerBetaPrime r s ℓ m =
      asymLowerBeta r s m + ((ℓ : ℝ) - 1) * ((s : ℝ) / (r : ℝ) - 1) := by rfl

/-- Incremental horizontal clump exponent
$\alpha'(\ell, m) = \alpha(m) + (\ell - 1)(s / r - 1)$. -/
noncomputable def asymLowerAlphaPrime (r s ℓ m : ℕ) : ℝ :=
  asymLowerAlpha r s m + ((ℓ : ℝ) - 1) * ((s : ℝ) / (r : ℝ) - 1)

theorem asymLowerAlphaPrime_def (r s ℓ m : ℕ) :
    asymLowerAlphaPrime r s ℓ m =
      asymLowerAlpha r s m + ((ℓ : ℝ) - 1) * ((s : ℝ) / (r : ℝ) - 1) := by rfl

theorem asymLineGamma_self {r : ℕ} (hr : 1 ≤ r) : asymLineGamma r r = (r : ℝ) - 1 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [asymLineGamma_def]; field_simp

theorem asymLowerBeta_zero (r s : ℕ) : asymLowerBeta r s 0 = asymLineGamma r s := by
  simp [asymLowerBeta_def]

theorem asymLowerAlpha_zero (r s : ℕ) : asymLowerAlpha r s 0 = asymLineGamma r s := by
  simp [asymLowerAlpha_def]

theorem asymLowerBeta_pred {r s : ℕ} (hr : 1 ≤ r) : asymLowerBeta r s (r - 1) = 0 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [asymLowerBeta_def, asymLineGamma_def, Nat.cast_sub hr, Nat.cast_one]
  field_simp; ring

theorem asymLowerBetaPrime_one (r s m : ℕ) :
    asymLowerBetaPrime r s 1 m = asymLowerBeta r s m := by
  simp [asymLowerBetaPrime_def]

theorem asymLowerAlphaPrime_one (r s m : ℕ) :
    asymLowerAlphaPrime r s 1 m = asymLowerAlpha r s m := by
  simp [asymLowerAlphaPrime_def]

theorem asymLowerBetaPrime_le_beta {r s ℓ m : ℕ} (hsr : s < r) (hℓ : 1 ≤ ℓ) :
    asymLowerBetaPrime r s ℓ m ≤ asymLowerBeta r s m := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr' : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [asymLowerBetaPrime_def]; nlinarith

theorem asymLowerAlphaPrime_le_alpha {r s ℓ m : ℕ} (hsr : s < r) (hℓ : 1 ≤ ℓ) :
    asymLowerAlphaPrime r s ℓ m ≤ asymLowerAlpha r s m := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr' : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [asymLowerAlphaPrime_def]; nlinarith

theorem asymLowerAlpha_one_lt_beta_one {r s : ℕ} (hsr : s < r) :
    asymLowerAlpha r s 1 < asymLowerBeta r s 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr' : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  rw [asymLowerAlpha_def, asymLowerBeta_def]; push_cast; linarith

/-- Base horizontal optimization ($\ell = 1$): for $0 \le a \le r - 2$ and $s < r$,
$\beta(a) - (r - a) \le s / r - 2$. -/
theorem asymLowerHoriz_base_inner_le {r s a : ℕ} (hsr : s < r) (ha : a ≤ r - 2) (hr2 : 2 ≤ r) :
    asymLowerBeta r s a - ((r - a : ℕ) : ℝ) ≤ (s : ℝ) / (r : ℝ) - 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr' : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have ha_le_r : a ≤ r := by omega
  have ha' : (a : ℝ) ≤ (r : ℝ) - 2 := by
    have := Nat.cast_le (α := ℝ).mpr ha
    rwa [Nat.cast_sub hr2, Nat.cast_ofNat] at this
  rw [asymLowerBeta_def, asymLineGamma_eq_sub (by omega), Nat.cast_sub ha_le_r]
  have hid : (r : ℝ) * ((s : ℝ) / (r : ℝ)) = (s : ℝ) := mul_div_cancel₀ _ hr_pos.ne'
  nlinarith

/-- Induction step vertical inner optimization: for $1 \le a \le s < r$ and $\ell \ge 1$,
$\alpha'(\ell, a) - (s - a) \le \ell (s / r - 1) - s / r$. -/
theorem asymLowerVert_step_inner_le {r s ℓ a : ℕ} (hsr : s < r) (ha1 : 1 ≤ a) (has : a ≤ s) :
    asymLowerAlphaPrime r s ℓ a - ((s - a : ℕ) : ℝ) ≤
      (ℓ : ℝ) * ((s : ℝ) / (r : ℝ) - 1) - (s : ℝ) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr' : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  rw [asymLowerAlphaPrime_def, asymLowerAlpha_def, asymLineGamma_eq_sub (by omega),
    Nat.cast_sub has]
  nlinarith

/-- Induction step vertical outer optimization: for $b < m$ and $s < r$,
$\beta(b) + (m - b)(\ell (s / r - 1) - s / r) \le \beta'(\ell + 1, m)$. -/
theorem asymLowerVert_step_outer_le {r s ℓ m b : ℕ} (hsr : s < r) (hbm : b < m) :
    asymLowerBeta r s b + ((m - b : ℕ) : ℝ) * ((ℓ : ℝ) * ((s : ℝ) / (r : ℝ) - 1) -
      (s : ℝ) / (r : ℝ)) ≤ asymLowerBetaPrime r s (ℓ + 1) m := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr' : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have hmb : (1 : ℝ) ≤ (m : ℝ) - (b : ℝ) := by
    have : b + 1 ≤ m := hbm
    have h' : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have hℓ' : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hprod : ((m : ℝ) - (b : ℝ) - 1) * ((ℓ : ℝ) * ((s : ℝ) / (r : ℝ) - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hℓ' (by linarith))
  rw [asymLowerBeta_def, asymLowerBetaPrime_def, asymLowerBeta_def, Nat.cast_sub hbm.le,
    Nat.cast_add, Nat.cast_one]
  linarith

/-- Induction step horizontal inner optimization: for $1 \le a \le r - 2$ and $s < r$,
$\beta'(\ell + 1, a) - (r - a) \le (s / r - 2) + \ell (s / r - 1)$. -/
theorem asymLowerHoriz_step_inner_le {r s ℓ a : ℕ} (hsr : s < r) (hr2 : 2 ≤ r) (ha : a ≤ r - 2) :
    asymLowerBetaPrime r s (ℓ + 1) a - ((r - a : ℕ) : ℝ) ≤
      ((s : ℝ) / (r : ℝ) - 2) + (ℓ : ℝ) * ((s : ℝ) / (r : ℝ) - 1) := by
  have hbase := asymLowerHoriz_base_inner_le hsr ha hr2
  rw [asymLowerBetaPrime_def, Nat.cast_add, Nat.cast_one]
  linarith

/-- Induction step horizontal outer optimization: for $b < m$ and $s < r$,
$\alpha(b) + (m - b)((s / r - 2) + \ell (s / r - 1)) \le \alpha'(\ell + 1, m)$. -/
theorem asymLowerHoriz_step_outer_le {r s ℓ m b : ℕ} (hsr : s < r) (hbm : b < m) :
    asymLowerAlpha r s b + ((m - b : ℕ) : ℝ) *
      (((s : ℝ) / (r : ℝ) - 2) + (ℓ : ℝ) * ((s : ℝ) / (r : ℝ) - 1)) ≤
      asymLowerAlphaPrime r s (ℓ + 1) m := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr' : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have hmb : (1 : ℝ) ≤ (m : ℝ) - (b : ℝ) := by
    have h' : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show b + 1 ≤ m by omega)
    linarith
  have hℓ' : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hprod : ((m : ℝ) - (b : ℝ) - 1) * ((ℓ : ℝ) * ((s : ℝ) / (r : ℝ) - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hℓ' (by linarith))
  rw [asymLowerAlpha_def, asymLowerAlphaPrime_def, asymLowerAlpha_def, Nat.cast_sub hbm.le,
    Nat.cast_add, Nat.cast_one]
  linarith

/-- Symmetric clump upper-power exponent $\alpha(m) = m (\gamma' - r) + \gamma'$ where
$\gamma' = r - 1 - \varepsilon$. -/
noncomputable def symLowerAlpha (r : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * (((r : ℝ) - 1 - ε) - (r : ℝ)) + ((r : ℝ) - 1 - ε)

theorem symLowerAlpha_def (r : ℕ) (ε : ℝ) (m : ℕ) :
    symLowerAlpha r ε m = (m : ℝ) * (((r : ℝ) - 1 - ε) - (r : ℝ)) + ((r : ℝ) - 1 - ε) := by rfl

/-- Symmetric incremental clump exponent $\alpha'(\ell, m) = \alpha(m) - (\ell - 1)\varepsilon$. -/
noncomputable def symLowerAlphaPrime (r : ℕ) (ε : ℝ) (ℓ m : ℕ) : ℝ :=
  symLowerAlpha r ε m - ((ℓ : ℝ) - 1) * ε

theorem symLowerAlphaPrime_def (r : ℕ) (ε : ℝ) (ℓ m : ℕ) :
    symLowerAlphaPrime r ε ℓ m = symLowerAlpha r ε m - ((ℓ : ℝ) - 1) * ε := by rfl

theorem symLowerAlpha_zero (r : ℕ) (ε : ℝ) : symLowerAlpha r ε 0 = (r : ℝ) - 1 - ε := by
  simp [symLowerAlpha_def]

theorem symLowerAlpha_pred_lt_zero {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    symLowerAlpha r ε (r - 1) < 0 := by
  rw [symLowerAlpha_def, Nat.cast_sub hr, Nat.cast_one]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

theorem symLowerAlphaPrime_one (r : ℕ) (ε : ℝ) (m : ℕ) :
    symLowerAlphaPrime r ε 1 m = symLowerAlpha r ε m := by
  simp [symLowerAlphaPrime_def]

theorem symLowerAlphaPrime_le_alpha {r ℓ m : ℕ} {ε : ℝ} (hε : 0 < ε) (hℓ : 1 ≤ ℓ) :
    symLowerAlphaPrime r ε ℓ m ≤ symLowerAlpha r ε m := by
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [symLowerAlphaPrime_def]; nlinarith

theorem symLower_step_inner_le {r ℓ a : ℕ} {ε : ℝ} (hε : 0 < ε) (ha1 : 1 ≤ a) (har : a ≤ r) :
    symLowerAlphaPrime r ε ℓ a - ((r - a : ℕ) : ℝ) ≤
      (((r : ℝ) - 1 - ε) - (r : ℝ)) - (ℓ : ℝ) * ε := by
  have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  rw [symLowerAlphaPrime_def, symLowerAlpha_def, Nat.cast_sub har]
  nlinarith

theorem symLower_step_outer_le {r ℓ m b : ℕ} {ε : ℝ} (hε : 0 < ε) (hbm : b < m) :
    symLowerAlpha r ε b + ((m - b : ℕ) : ℝ) *
      ((((r : ℝ) - 1 - ε) - (r : ℝ)) - (ℓ : ℝ) * ε) ≤ symLowerAlphaPrime r ε (ℓ + 1) m := by
  have hmb : (1 : ℝ) ≤ (m : ℝ) - (b : ℝ) := by
    have h' : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show b + 1 ≤ m by omega)
    linarith
  have hℓ' : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hprod : 0 ≤ ((m : ℝ) - (b : ℝ) - 1) * ((ℓ : ℝ) * ε) :=
    mul_nonneg (by linarith) (mul_nonneg hℓ' hε.le)
  rw [symLowerAlpha_def, symLowerAlphaPrime_def, symLowerAlpha_def, Nat.cast_sub hbm.le,
    Nat.cast_add, Nat.cast_one]
  linarith

end Exponents

/-! ### 2. Saturation locality and horizontal witness transfer -/

section SaturationHelpers

/-- Column locality of `lineLowerVertSat`: adding blue columns other than $c$ cannot cause $c$ to
become newly vertically saturated. -/
theorem notMem_lineLowerVertSat_of_subset {thresh ρ n : ℕ} (hn : 1 ≤ n)
    {R C₁ C₂ : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {c : ℤ} (hC : C₁ ⊆ C₂) (hc₂ : c ∉ C₂)
    (hnot : c ∉ lineLowerVertSat thresh ρ n R C₁ ξ₀) :
    c ∉ lineLowerVertSat thresh ρ n R C₂ ξ₀ := by
  intro hc_sat; apply hnot
  rw [mem_lineLowerVertSat] at hc_sat ⊢
  rcases hc_sat with hcC₂ | ⟨hcI, y, hyI, hcnt⟩
  · exact absurd hcC₂ hc₂
  · refine Or.inr ⟨hcI, y, hyI, ?_⟩
    have hcyB : (c, y) ∈ latticeBox2D n :=
      mem_latticeBox2D.mpr ⟨Finset.mem_Ico.mp hcI, Finset.mem_Ico.mp hyI⟩
    have heq : ((crossPeriodicVertNhd ρ n (c, y) : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C₂ ξ₀) =
        ((crossPeriodicVertNhd ρ n (c, y) : Set (ℤ × ℤ)) ∩ lineLowerOcc n R C₁ ξ₀) := by
      ext z; simp only [Set.mem_inter_iff, Finset.mem_coe]
      refine and_congr_right fun hzN ↦ ⟨fun hz2 ↦ ?_, fun hz1 ↦
        lineLowerOcc_mono Subset.rfl hC Subset.rfl hz1⟩
      have hz := (mem_crossPeriodicVertNhd_iff hn hcyB).mp hzN
      rw [lineLowerOcc_def] at hz2 ⊢
      rcases hz2 with hξ | hblue
      · exact Or.inl hξ
      · rcases (mem_bpCompBlueSet.mp hblue).2 with hzR | hzC
        · exact Or.inr (mem_bpCompBlueSet.mpr ⟨hz.1, Or.inl hzR⟩)
        · exact absurd (by simpa [hz.2.1] using hzC) hc₂
    rw [crossPeriodicVertCount_def, ← heq, ← crossPeriodicVertCount_def]; exact hcnt

/-- Row locality of `lineLowerHorizSat`: adding blue rows other than $y$ cannot cause $y$ to
become newly horizontally saturated. -/
theorem notMem_lineLowerHorizSat_of_subset {thresh ρ n : ℕ} (hn : 1 ≤ n)
    {R₁ R₂ C : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {y : ℤ} (hR : R₁ ⊆ R₂) (hy₂ : y ∉ R₂)
    (hnot : y ∉ lineLowerHorizSat thresh ρ n R₁ C ξ₀) :
    y ∉ lineLowerHorizSat thresh ρ n R₂ C ξ₀ := by
  rw [← lineLowerVertSat_swap_image] at hnot ⊢
  exact notMem_lineLowerVertSat_of_subset hn hR hy₂ hnot

/-- Horizontal counterpart of `exists_vert_sat_witness_bounded`, obtained by transpose symmetry. -/
theorem exists_horiz_sat_witness_bounded {thresh ρ n a_max : ℕ} (hn : 1 ≤ n)
    {R C C_prev : Finset ℤ} {ξ₀ : Set (ℤ × ℤ)} {y : ℤ}
    (hno : periodicClumpsIn n (3 * ρ) (a_max + 1) C = ∅)
    (hy : y ∈ lineLowerHorizSat thresh ρ n R C ξ₀ \ R) :
    ∃ x ∈ Finset.Ico (0 : ℤ) n, ∃ A ⊆ (periodicBall n ρ x).filter (· ∈ C),
      #A ≤ a_max ∧
      (C_prev ⊆ C → y ∉ lineLowerHorizSat thresh ρ n R C_prev ξ₀ → 1 ≤ #A ∧ ¬ A ⊆ C_prev) ∧
      ∃ K ⊆ periodicBall n ρ x \ C, #K = thresh - #A ∧ ∀ x' ∈ K, (x', y) ∈ ξ₀ := by
  have hy' : y ∈ lineLowerVertSat thresh ρ n C R (Prod.swap '' ξ₀) \ R := by
    rwa [lineLowerVertSat_swap_image]
  obtain ⟨x, hxI, A, hAsub, hAle, hnew, K, hKsub, hKcard, hKξ⟩ :=
    exists_vert_sat_witness_bounded (R_prev := C_prev) hn hno hy'
  refine ⟨x, hxI, A, hAsub, hAle, fun hCp hnot ↦ ?_, K, hKsub, hKcard, fun x' hx' ↦ ?_⟩
  · refine hnew hCp ?_; rwa [lineLowerVertSat_swap_image]
  · obtain ⟨z, hzξ, hzeq⟩ := hKξ x' hx'
    have hz : z = (x', y) := by rw [← Prod.swap_swap z, hzeq]; rfl
    exact hz ▸ hzξ

theorem periodicClumpsIn_empty_of_pos {n D m : ℕ} (hm : 1 ≤ m) :
    periodicClumpsIn n D m ∅ = ∅ := by
  ext S; simp only [mem_periodicClumpsIn, Finset.notMem_empty, iff_false, not_and]
  intro hS hcl; rw [isPeriodicClump_def] at hcl
  have hS0 : S = ∅ := Finset.subset_empty.mp hS
  rw [hS0, Finset.card_empty] at hcl; omega

end SaturationHelpers

/-! ### 3. Measurability, `PowerUpper`, and reusable FKG step wrappers -/

section PowerUpperHelpers

theorem measurable_natCast_of_congr_box {n : ℕ} {f : Set (ℤ × ℤ) → ℕ}
    (hcongr : ∀ ξ₀ ξ₀' : Set (ℤ × ℤ),
      ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)) →
      f ξ₀ = f ξ₀') :
    Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦ (f ξ₀ : ℝ≥0∞)) :=
  measurable_from_top.comp (measurable_to_countable' fun _ ↦
    measurableSet_of_congr_box (n := n) fun _ _ heq ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hcongr _ _ heq])

theorem powerUpper_zero_natCast {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} (α : ℝ) :
    PowerUpper μ (fun _ _ ↦ ((0 : ℕ) : ℝ≥0∞)) α := by
  rw [powerUpper_def]; intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  have hpos : 0 < ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) :=
    ENNReal.ofReal_pos.mpr (mul_pos hε (Real.rpow_pos_of_pos hp (-α)))
  have hemp : {ω : Ω p | ENNReal.ofReal (ε * (p : ℝ) ^ (-α)) ≤ ((0 : ℕ) : ℝ≥0∞)} = ∅ := by
    ext _; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Nat.cast_zero]
    exact not_le_of_gt hpos
  rw [hemp]; simp

theorem powerUpper_of_isLittleO_natCast {n : unitInterval → ℕ} {γ : ℝ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-γ)) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p _ ↦ (n p : ℝ≥0∞)) γ := by
  rw [powerUpper_def]; intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pos_smallProbFilter, hn.bound (half_pos hε)] with p hp hb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hb
  have hrp : 0 < (p : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hp (-γ)
  have hlt : (n p : ℝ) < ε * (p : ℝ) ^ (-γ) := by nlinarith
  have hemp : {ξ₀ : Set (ℤ × ℤ) | ENNReal.ofReal (ε * (p : ℝ) ^ (-γ)) ≤ (n p : ℝ≥0∞)} = ∅ := by
    ext _; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hle
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hle
    linarith
  rw [hemp]; simp

/-- Eventual deterministic bound `n p ≤ η * p^{-γ}` from `n = o(p^{-γ})`. -/
theorem eventually_natCast_le_mul_rpow_of_isLittleO {n : unitInterval → ℕ} {γ η : ℝ}
    (hη : 0 < η)
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter] fun p ↦ (p : ℝ) ^ (-γ)) :
    ∀ᶠ p : unitInterval in smallProbFilter, (n p : ℝ) ≤ η * (p : ℝ) ^ (-γ) := by
  filter_upwards [eventually_pos_smallProbFilter, hn.bound hη] with p hp hb
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hb

/-- Eventual bound `1 ≤ n p` from `p^{-α} = o(n)` with `α > 0`. -/
theorem eventually_one_le_of_rpow_pos_isLittleO {α : ℝ} (hα : 0 < α) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-α)) =o[smallProbFilter] fun p ↦ (n p : ℝ)) :
    ∀ᶠ p : unitInterval in smallProbFilter, 1 ≤ n p := by
  have htop := (tendsto_rpow_neg_atTop_smallProbFilter hα).eventually_ge_atTop 1
  filter_upwards [eventually_pos_smallProbFilter, htop, hn.bound zero_lt_one] with p hp hge1 hb
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
    Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hb
  exact_mod_cast hge1.trans hb

/-- From `PowerUpper` on an `ℕ`-valued family, the event `N p ξ₀ ≤ η * p^{-α}` holds with high
probability for every `η > 0`. -/
theorem withHighProb_le_eta_rpow_of_powerUpper {N : unitInterval → Set (ℤ × ℤ) → ℕ} {α η : ℝ}
    (hη : 0 < η)
    (hmeas : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | (N p ξ₀ : ℝ) ≤ η * (p : ℝ) ^ (-α)})
    (hpu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (N p ξ₀ : ℝ≥0∞)) α) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ : Set (ℤ × ℤ) | (N p ξ₀ : ℝ) ≤ η * (p : ℝ) ^ (-α)}) := by
  rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hmeas)]
  refine tendsto_measureReal_zero_of_eventually_subset ((powerUpper_def ..).mp hpu η hη) ?_
  filter_upwards [eventually_pos_smallProbFilter] with p _ ξ₀ hnot
  have hgt : η * (p : ℝ) ^ (-α) < (N p ξ₀ : ℝ) := lt_of_not_ge hnot
  rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hgt.le

/-- Finite intersection of `WithHighProb` events indexed by a `Finset`. -/
theorem withHighProb_biInter_finset {ι : Type*} {Ω : unitInterval → Type*}
    [∀ p, MeasurableSpace (Ω p)] {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    (s : Finset ι) {E : ι → ∀ p, Set (Ω p)}
    (hm : ∀ i ∈ s, ∀ᶠ p in smallProbFilter, MeasurableSet (E i p))
    (hwhp : ∀ i ∈ s, WithHighProb μ (E i)) :
    WithHighProb μ (fun p ↦ ⋂ i ∈ s, E i p) := by
  classical
  have hmeas_bi : ∀ t : Finset ι, (∀ i ∈ t, ∀ᶠ p in smallProbFilter, MeasurableSet (E i p)) →
      ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ i ∈ t, E i p) := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; exact Eventually.of_forall fun _ ↦ by simp
    | insert a t _ iht =>
      intro ht
      filter_upwards [ht a (Finset.mem_insert_self a t),
        iht (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))] with p hpa hpt
      simpa [Set.biInter_insert] using hpa.inter hpt
  induction s using Finset.induction_on with
  | empty =>
    rw [withHighProb_def]
    simp [probReal_univ]
  | insert a s _ ih =>
    have hEa := hwhp a (Finset.mem_insert_self a s)
    have hma := hm a (Finset.mem_insert_self a s)
    have hEs := ih (fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hwhp i (Finset.mem_insert_of_mem hi))
    have hms := hmeas_bi s (fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))
    have hinter := hEa.inter hEs hma hms
    refine hinter.mono (Eventually.of_forall fun p ξ₀ h ↦ ?_)
    simpa [Set.biInter_insert] using h

/-- Reusable FKG-to-`PowerUpper` step for newly created vertical $3\rho$-clumps.
Given a per-step finite good-history family `G η p` with uniform FKG sum bound
`C * η * p^{-α_out}`, concludes `PowerUpper` with exponent `α_out`. -/
theorem powerUpper_fkg_vert_step {H : Type*}
    {thresh ρ m a_min a_max : ℕ} {n : unitInterval → ℕ}
    (hist : unitInterval → Set (ℤ × ℤ) → H) (R C_fn : unitInterval → H → Finset ℤ)
    (avail : unitInterval → H → ℕ → Finset (Finset ℤ))
    {N : unitInterval → Set (ℤ × ℤ) → ℕ} {α_out C_const : ℝ} (hC : 0 ≤ C_const)
    (hN_congr : ∀ p ξ₀ ξ₀',
      ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D (n p) : Set (ℤ × ℤ)) →
      N p ξ₀ = N p ξ₀')
    (hgood : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ G : unitInterval → Finset H,
        WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ↦ {ξ₀ | hist p ξ₀ ∈ G p}) ∧
        (∀ᶠ p in smallProbFilter,
          (∀ h ∈ G p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | hist p ξ₀ = h}) ∧
          (∀ h ∈ G p, ∀ ξ₀ ξ₀' : Set (ℤ × ℤ),
            ξ₀ ∩ bpCompBlueSet (n p) (R p h) (C_fn p h) =
              ξ₀' ∩ bpCompBlueSet (n p) (R p h) (C_fn p h) →
            ξ₀ ∩ (bpCompBlueSet (n p) (R p h) (C_fn p h))ᶜ ⊆
              ξ₀' ∩ (bpCompBlueSet (n p) (R p h) (C_fn p h))ᶜ →
            hist p ξ₀' = h → hist p ξ₀ = h) ∧
          (∀ ξ₀, hist p ξ₀ ∈ G p → N p ξ₀ =
            #(periodicClumpsIn (n p) (3 * ρ) m
                (lineLowerVertSat thresh ρ (n p) (R p (hist p ξ₀)) (C_fn p (hist p ξ₀)) ξ₀) \
              periodicClumpsIn (n p) (3 * ρ) m (C_fn p (hist p ξ₀)))) ∧
          (∀ h ∈ G p, ∀ ξ₀ : Set (ℤ × ℤ), hist p ξ₀ = h →
            ∀ c ∈ lineLowerVertSat thresh ρ (n p) (R p h) (C_fn p h) ξ₀ \ C_fn p h,
              ∃ a ∈ Finset.Icc a_min a_max, ∃ y ∈ Finset.Ico (0 : ℤ) (n p),
                (a = 0 ∨ ∃ A ∈ avail p h a, ∃ hA : A.Nonempty,
                  periodicDist (n p) y (A.min' hA) ≤ ρ) ∧
                ∃ K ⊆ periodicBall (n p) ρ y \ R p h, #K = thresh - a ∧
                  ∀ y' ∈ K, (c, y') ∈ ξ₀) ∧
          (∀ h ∈ G p,
            ∑ b ∈ Finset.range m,
              (((2 * (3 * ρ) + 1) ^ m *
                (if b = 0 then n p else #(periodicClumpsIn (n p) (3 * ρ) b (C_fn p h))) : ℕ) : ℝ) *
              (∑ a ∈ Finset.Icc a_min a_max,
                (((if a = 0 then n p else #(avail p h a)) *
                  (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
                (p : ℝ) ^ (thresh - a)) ^ (m - b) ≤ C_const * η * (p : ℝ) ^ (-α_out)))) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (N p ξ₀ : ℝ≥0∞)) α_out := by
  classical
  refine powerUpper_of_good_lintegral_eta hC fun η hη hη1 ↦ ?_
  obtain ⟨G, hwhpG, hev⟩ := hgood η hη hη1
  let Gset : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦ {ξ₀ | hist p ξ₀ ∈ G p}
  have hmG : ∀ᶠ p in smallProbFilter, MeasurableSet (Gset p) := by
    filter_upwards [hev] with p hp
    have heq : Gset p = ⋃ h ∈ G p, {ξ₀ | hist p ξ₀ = h} := by ext ξ₀; simp [Gset]
    rw [heq]; exact (G p).measurableSet_biUnion hp.1
  refine ⟨Gset, hmG, hwhpG, ?_, ?_⟩
  · filter_upwards [hmG] with p hmp
    exact ((measurable_natCast_of_congr_box (hN_congr p)).indicator hmp).aemeasurable
  · filter_upwards [eventually_pos_smallProbFilter, hev] with p hp ⟨hmeas, hlow, hNeq, hwit, hub⟩
    have hind : (Gset p).indicator (fun ξ₀ ↦ (N p ξ₀ : ℝ≥0∞)) =
        fun ξ₀ ↦ if hist p ξ₀ ∈ G p then
          (#(periodicClumpsIn (n p) (3 * ρ) m
              (lineLowerVertSat thresh ρ (n p) (R p (hist p ξ₀)) (C_fn p (hist p ξ₀)) ξ₀) \
            periodicClumpsIn (n p) (3 * ρ) m (C_fn p (hist p ξ₀))) : ℝ≥0∞) else 0 := by
      funext ξ₀; by_cases hmem : hist p ξ₀ ∈ G p
      · simp only [Gset, Set.mem_ofPred_eq, hmem, Set.indicator_of_mem, ↓reduceIte, hNeq ξ₀ hmem]
      · simp [Gset, hmem]
    rw [hind]
    refine (lintegral_new_vert_clumps_le_of_fkg p (hist p) (R p) (C_fn p) (avail p) (G p)
      hmeas hlow hwit).trans (ENNReal.ofReal_le_ofReal ?_)
    exact sum_prob_history_mul_le p (hist p) (G p) hmeas
      (mul_nonneg (mul_nonneg hC hη.le) (Real.rpow_pos_of_pos hp _).le) hub

/-- Horizontal counterpart of `powerUpper_fkg_vert_step`. -/
theorem powerUpper_fkg_horiz_step {H : Type*}
    {thresh ρ m a_min a_max : ℕ} {n : unitInterval → ℕ}
    (hist : unitInterval → Set (ℤ × ℤ) → H) (R C_fn : unitInterval → H → Finset ℤ)
    (avail : unitInterval → H → ℕ → Finset (Finset ℤ))
    {N : unitInterval → Set (ℤ × ℤ) → ℕ} {α_out C_const : ℝ} (hC : 0 ≤ C_const)
    (hN_congr : ∀ p ξ₀ ξ₀',
      ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D (n p) : Set (ℤ × ℤ)) →
      N p ξ₀ = N p ξ₀')
    (hgood : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ G : unitInterval → Finset H,
        WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ↦ {ξ₀ | hist p ξ₀ ∈ G p}) ∧
        (∀ᶠ p in smallProbFilter,
          (∀ h ∈ G p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | hist p ξ₀ = h}) ∧
          (∀ h ∈ G p, ∀ ξ₀ ξ₀' : Set (ℤ × ℤ),
            ξ₀ ∩ bpCompBlueSet (n p) (R p h) (C_fn p h) =
              ξ₀' ∩ bpCompBlueSet (n p) (R p h) (C_fn p h) →
            ξ₀ ∩ (bpCompBlueSet (n p) (R p h) (C_fn p h))ᶜ ⊆
              ξ₀' ∩ (bpCompBlueSet (n p) (R p h) (C_fn p h))ᶜ →
            hist p ξ₀' = h → hist p ξ₀ = h) ∧
          (∀ ξ₀, hist p ξ₀ ∈ G p → N p ξ₀ =
            #(periodicClumpsIn (n p) (3 * ρ) m
                (lineLowerHorizSat thresh ρ (n p) (R p (hist p ξ₀)) (C_fn p (hist p ξ₀)) ξ₀) \
              periodicClumpsIn (n p) (3 * ρ) m (R p (hist p ξ₀)))) ∧
          (∀ h ∈ G p, ∀ ξ₀ : Set (ℤ × ℤ), hist p ξ₀ = h →
            ∀ y ∈ lineLowerHorizSat thresh ρ (n p) (R p h) (C_fn p h) ξ₀ \ R p h,
              ∃ a ∈ Finset.Icc a_min a_max, ∃ x ∈ Finset.Ico (0 : ℤ) (n p),
                (a = 0 ∨ ∃ A ∈ avail p h a, ∃ hA : A.Nonempty,
                  periodicDist (n p) x (A.min' hA) ≤ ρ) ∧
                ∃ K ⊆ periodicBall (n p) ρ x \ C_fn p h, #K = thresh - a ∧
                  ∀ x' ∈ K, (x', y) ∈ ξ₀) ∧
          (∀ h ∈ G p,
            ∑ b ∈ Finset.range m,
              (((2 * (3 * ρ) + 1) ^ m *
                (if b = 0 then n p else #(periodicClumpsIn (n p) (3 * ρ) b (R p h))) : ℕ) : ℝ) *
              (∑ a ∈ Finset.Icc a_min a_max,
                (((if a = 0 then n p else #(avail p h a)) *
                  (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
                (p : ℝ) ^ (thresh - a)) ^ (m - b) ≤ C_const * η * (p : ℝ) ^ (-α_out)))) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (N p ξ₀ : ℝ≥0∞)) α_out := by
  classical
  refine powerUpper_of_good_lintegral_eta hC fun η hη hη1 ↦ ?_
  obtain ⟨G, hwhpG, hev⟩ := hgood η hη hη1
  let Gset : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦ {ξ₀ | hist p ξ₀ ∈ G p}
  have hmG : ∀ᶠ p in smallProbFilter, MeasurableSet (Gset p) := by
    filter_upwards [hev] with p hp
    have heq : Gset p = ⋃ h ∈ G p, {ξ₀ | hist p ξ₀ = h} := by ext ξ₀; simp [Gset]
    rw [heq]; exact (G p).measurableSet_biUnion hp.1
  refine ⟨Gset, hmG, hwhpG, ?_, ?_⟩
  · filter_upwards [hmG] with p hmp
    exact ((measurable_natCast_of_congr_box (hN_congr p)).indicator hmp).aemeasurable
  · filter_upwards [eventually_pos_smallProbFilter, hev] with p hp ⟨hmeas, hlow, hNeq, hwit, hub⟩
    have hind : (Gset p).indicator (fun ξ₀ ↦ (N p ξ₀ : ℝ≥0∞)) =
        fun ξ₀ ↦ if hist p ξ₀ ∈ G p then
          (#(periodicClumpsIn (n p) (3 * ρ) m
              (lineLowerHorizSat thresh ρ (n p) (R p (hist p ξ₀)) (C_fn p (hist p ξ₀)) ξ₀) \
            periodicClumpsIn (n p) (3 * ρ) m (R p (hist p ξ₀))) : ℝ≥0∞) else 0 := by
      funext ξ₀; by_cases hmem : hist p ξ₀ ∈ G p
      · simp only [Gset, Set.mem_ofPred_eq, hmem, Set.indicator_of_mem, ↓reduceIte, hNeq ξ₀ hmem]
      · simp [Gset, hmem]
    rw [hind]
    refine (lintegral_new_horiz_clumps_le_of_fkg p (hist p) (R p) (C_fn p) (avail p) (G p)
      hmeas hlow hwit).trans (ENNReal.ofReal_le_ofReal ?_)
    exact sum_prob_history_mul_le p (hist p) (G p) hmeas
      (mul_nonneg (mul_nonneg hC hη.le) (Real.rpow_pos_of_pos hp _).le) hub

end PowerUpperHelpers

/-! ### 4. Periodic-density and hitting-time lower-power bridges -/

section DensityAndLowerPower

/-- Markov bound on the initial black density inside $B_n$:
$\mathbb{P}(|\xi_0 \cap B_n| \ge \delta n^2) \le p / \delta$. -/
theorem prob_initial_black_density_le_box {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {δ : ℝ}
    (hδ : 0 < δ) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | δ * (n : ℝ) ^ 2 ≤ ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).ncard : ℝ)} ≤
      (p : ℝ) / δ := by
  classical
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  let N₀ : Set (ℤ × ℤ) → ℝ := fun ξ₀ ↦ ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).ncard : ℝ)
  have hN₀_eq : N₀ = fun ξ₀ ↦ ∑ x ∈ latticeBox2D n,
      ({ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀}).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ := by
    funext ξ₀
    have hcard : (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).ncard =
        #((latticeBox2D n).filter fun x ↦ x ∈ ξ₀) := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, and_comm]
    dsimp only [N₀]; rw [hcard, Finset.sum_indicator_eq_sum_filter]; simp
  have hm_pt : ∀ x : ℤ × ℤ, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀} := fun x ↦ by
    have heq : {ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀} =
        {ξ₀ : Set (ℤ × ℤ) | (({x} : Finset (ℤ × ℤ)) : Set _) ⊆ ξ₀} := by ext _; simp
    rw [heq]; exact measurableSet_subset_finset {x}
  have hint_pt : ∀ x : ℤ × ℤ,
      Integrable (({ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀}).indicator (1 : Set (ℤ × ℤ) → ℝ)) μ :=
    fun x ↦ (integrable_const (1 : ℝ)).indicator (hm_pt x)
  have hN₀_int : Integrable N₀ μ := by rw [hN₀_eq]; exact integrable_finsetSum _ fun x _ ↦ hint_pt x
  have hN₀_meas : Measurable N₀ := by
    rw [hN₀_eq]; exact Finset.measurable_sum _ fun x _ ↦ measurable_one.indicator (hm_pt x)
  have hint_val : ∫ ξ₀, N₀ ξ₀ ∂μ = (n : ℝ) ^ 2 * (p : ℝ) := by
    rw [hN₀_eq, integral_finsetSum _ fun x _ ↦ hint_pt x]
    have hterm : ∀ x ∈ latticeBox2D n,
        ∫ ξ₀, ({ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀}).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ ∂μ = (p : ℝ) := by
      intro x _; rw [integral_indicator_one (hm_pt x)]
      have heq : {ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀} =
          {ξ₀ : Set (ℤ × ℤ) | (({x} : Finset (ℤ × ℤ)) : Set _) ⊆ ξ₀} := by ext _; simp
      rw [heq, setBernoulli_real_subset_finset p (Set.subset_univ _)]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_latticeBox2D, nsmul_eq_mul]
    push_cast; rfl
  let E := {ξ₀ : Set (ℤ × ℤ) | δ * (n : ℝ) ^ 2 ≤ N₀ ξ₀}
  have hmE : MeasurableSet E := measurableSet_le measurable_const hN₀_meas
  have hmarkov : δ * (n : ℝ) ^ 2 * μ.real E ≤ (n : ℝ) ^ 2 * (p : ℝ) := by
    have h1 := integral_mono ((integrable_const _).indicator hmE) hN₀_int fun ξ₀ ↦ by
      by_cases hξ : ξ₀ ∈ E
      · rw [Set.indicator_of_mem hξ]; exact hξ
      · rw [Set.indicator_of_notMem hξ]; exact Nat.cast_nonneg _
    rwa [integral_indicator_const _ hmE, smul_eq_mul, mul_comm, hint_val] at h1
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn)
  rw [le_div_iff₀ hδ]; exact le_of_mul_le_mul_right (by linarith) hn2_pos

/-- Unified periodic-density decay bridge: if `crossGrowthPeriodicInf Z ρ (n p) ξ₀` is dominated
with high probability by `lineLowerOcc (n p) (R p ξ₀) (C p ξ₀) ξ₀` where `#(R p ξ₀), #(C p ξ₀)
≤_p α` and `p^{-α} ≪ n(p)`, then $|\xi_\infty| = o(n(p)^2)$ in probability. -/
theorem periodic_density_tendsto_zero_of_fixed_and_counts {Z : Set (ℕ × ℕ)} {ρ : ℕ}
    {n : unitInterval → ℕ} {R C : unitInterval → Set (ℤ × ℤ) → Finset ℤ} {α : ℝ}
    (hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-α)) =o[smallProbFilter] fun p ↦ (n p : ℝ))
    (hdom : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ¬ crossGrowthPeriodicInf Z ρ (n p) ξ₀ ⊆ lineLowerOcc (n p) (R p ξ₀) (C p ξ₀) ξ₀})
      smallProbFilter (nhds 0))
    (hR_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(R p ξ₀) : ℝ≥0∞)) α)
    (hC_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(C p ξ₀) : ℝ≥0∞)) α) :
    ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0) := by
  intro ε hε
  let μ := fun p : unitInterval ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)
  let E₁ : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦
    {ξ₀ | ¬ crossGrowthPeriodicInf Z ρ (n p) ξ₀ ⊆ lineLowerOcc (n p) (R p ξ₀) (C p ξ₀) ξ₀}
  let E₂ : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦
    {ξ₀ | (ε / 3) * (n p : ℝ) ≤ (#(R p ξ₀) : ℝ)}
  let E₃ : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦
    {ξ₀ | (ε / 3) * (n p : ℝ) ≤ (#(C p ξ₀) : ℝ)}
  let E₄ : unitInterval → Set (Set (ℤ × ℤ)) := fun p ↦
    {ξ₀ | (ε / 3) * (n p : ℝ) ^ 2 ≤ ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard : ℝ)}
  have hE₂ : Tendsto (fun p ↦ (μ p).real (E₂ p)) smallProbFilter (nhds 0) := by
    refine tendsto_measureReal_zero_of_eventually_subset
      ((powerUpper_def ..).mp hR_pu 1 zero_lt_one) ?_
    filter_upwards [eventually_pos_smallProbFilter, hn_lb.bound (by positivity : 0 < ε / 3)] with
      p hp hb ξ₀ hξ
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), one_mul]
    exact hb.trans hξ
  have hE₃ : Tendsto (fun p ↦ (μ p).real (E₃ p)) smallProbFilter (nhds 0) := by
    refine tendsto_measureReal_zero_of_eventually_subset
      ((powerUpper_def ..).mp hC_pu 1 zero_lt_one) ?_
    filter_upwards [eventually_pos_smallProbFilter, hn_lb.bound (by positivity : 0 < ε / 3)] with
      p hp hb ξ₀ hξ
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), one_mul]
    exact hb.trans hξ
  have hE₄ : Tendsto (fun p ↦ (μ p).real (E₄ p)) smallProbFilter (nhds 0) := by
    have hdiv : Tendsto (fun p : unitInterval ↦ (p : ℝ) / (ε / 3)) smallProbFilter (nhds 0) := by
      simpa using (tendsto_coe_smallProbFilter.mono_right nhdsWithin_le_nhds).div_const (ε / 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hn1] with p hpn
    exact prob_initial_black_density_le_box hpn p (by positivity)
  have hsum : Tendsto (fun p ↦
      (μ p).real (E₁ p) + (μ p).real (E₂ p) + (μ p).real (E₃ p) + (μ p).real (E₄ p))
      smallProbFilter (nhds 0) := by
    simpa using ((hdom.add hE₂).add hE₃).add hE₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn1] with p hpn
  have hsub : {ξ₀ : Set (ℤ × ℤ) | ε * (n p : ℝ) ^ 2 ≤
      ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)} ⊆
      ((E₁ p ∪ E₂ p) ∪ E₃ p) ∪ E₄ p := by
    intro ξ₀ hge; by_contra hnot
    have h1 : crossGrowthPeriodicInf Z ρ (n p) ξ₀ ⊆ lineLowerOcc (n p) (R p ξ₀) (C p ξ₀) ξ₀ :=
      by_contra fun h ↦ hnot (Or.inl (Or.inl (Or.inl h)))
    have h2 : (#(R p ξ₀) : ℝ) < (ε / 3) * (n p : ℝ) :=
      lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inl (Or.inr h)))
    have h3 : (#(C p ξ₀) : ℝ) < (ε / 3) * (n p : ℝ) :=
      lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inr h))
    have h4 : ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard : ℝ) < (ε / 3) * (n p : ℝ) ^ 2 :=
      lt_of_not_ge fun h ↦ hnot (Or.inr h)
    have hfin_box : (latticeBox2D (n p) : Set (ℤ × ℤ)).Finite := (latticeBox2D (n p)).finite_toSet
    have hfin_occ : (lineLowerOcc (n p) (R p ξ₀) (C p ξ₀) ξ₀).Finite :=
      hfin_box.subset (lineLowerOcc_subset_box _ _ _ _)
    have hncard : (crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard ≤
        (ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard + n p * (#(R p ξ₀) + #(C p ξ₀)) := by
      calc
        (crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard
          ≤ (lineLowerOcc (n p) (R p ξ₀) (C p ξ₀) ξ₀).ncard := Set.ncard_le_ncard h1 hfin_occ
        _ ≤ (ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard +
            (bpCompBlueSet (n p) (R p ξ₀) (C p ξ₀)).ncard := by
              rw [lineLowerOcc_def]; exact Set.ncard_union_le _ _
        _ ≤ (ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard + n p * (#(R p ξ₀) + #(C p ξ₀)) :=
            Nat.add_le_add_left (card_bpCompBlueSet_le _ _ _) _
    have hncard_R : ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ) ≤
        ((ξ₀ ∩ (latticeBox2D (n p) : Set (ℤ × ℤ))).ncard : ℝ) +
        (n p : ℝ) * ((#(R p ξ₀) : ℝ) + (#(C p ξ₀) : ℝ)) := by exact_mod_cast hncard
    have hnp_pos : (0 : ℝ) < (n p : ℝ) := Nat.cast_pos.mpr hpn
    have hblue_lt : (n p : ℝ) * ((#(R p ξ₀) : ℝ) + (#(C p ξ₀) : ℝ)) <
        (2 * ε / 3) * (n p : ℝ) ^ 2 := by nlinarith
    linarith [show ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ) from hge]
  calc
    (μ p).real {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)}
      ≤ (μ p).real (((E₁ p ∪ E₂ p) ∪ E₃ p) ∪ E₄ p) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (μ p).real ((E₁ p ∪ E₂ p) ∪ E₃ p) + (μ p).real (E₄ p) := measureReal_union_le _ _
    _ ≤ (μ p).real (E₁ p ∪ E₂ p) + (μ p).real (E₃ p) + (μ p).real (E₄ p) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (μ p).real (E₁ p) + (μ p).real (E₂ p) + (μ p).real (E₃ p) + (μ p).real (E₄ p) :=
        add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl

/-- From periodic-density decay on $p^{-(\gamma - \delta)} \ll n \ll p^{-\gamma}$ (with
$0 < \delta < \gamma$), concludes the critical-scale stochastic lower bound $T \gtrsim p^{-\gamma}$
and hence `IsLowerPower Z ρ γ`. -/
theorem stochGe_rpow_of_periodic_density_range {Z : Set (ℕ × ℕ)} {ρ : ℕ} (hρ : 1 ≤ ρ)
    {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ)
    (hdens : ∀ {n : unitInterval → ℕ},
      ((fun p : unitInterval ↦ (p : ℝ) ^ (-(γ - δ))) =o[smallProbFilter] fun p ↦ (n p : ℝ)) →
      ((fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter] fun p ↦ (p : ℝ) ^ (-γ)) →
      ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)})
        smallProbFilter (nhds 0)) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-γ)) := by
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochGe_iff_tendsto_prob_le ha_pos]
  intro t ht_nn ht_o
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  let n : unitInterval → ℕ := fun p ↦
    ⌊(p : ℝ) ^ (-(γ - δ / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2⌋₊
  have hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(γ - δ))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hp_d := (tendsto_rpow_pos_zero_smallProbFilter (half_pos hδ)).eventually (gt_mem_nhds hc)
    filter_upwards [eventually_pos_smallProbFilter, ht_nn, hp_d] with p hp hpt hlt
    have hfl : (p : ℝ) ^ (-(γ - δ / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2 < (n p : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hn_ge : (p : ℝ) ^ (-(γ - δ / 2)) ≤ (n p : ℝ) := by nlinarith
    have hmul_id : (p : ℝ) ^ (-(γ - δ)) = (p : ℝ) ^ (δ / 2) * (p : ℝ) ^ (-(γ - δ / 2)) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _), hmul_id]
    calc
      (p : ℝ) ^ (δ / 2) * (p : ℝ) ^ (-(γ - δ / 2))
        ≤ c * (p : ℝ) ^ (-(γ - δ / 2)) :=
          mul_le_mul_of_nonneg_right hlt.le (Real.rpow_pos_of_pos hp _).le
      _ ≤ c * (n p : ℝ) := mul_le_mul_of_nonneg_left hn_ge hc.le
  have hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter] fun p ↦ (p : ℝ) ^ (-γ) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have h1 := (tendsto_rpow_pos_zero_smallProbFilter (half_pos hδ)).eventually
      (gt_mem_nhds (by positivity : 0 < c / 3))
    have h2 := ht_o.bound (by positivity : 0 < c / (6 * (ρ : ℝ)))
    have h3 := (tendsto_rpow_pos_zero_smallProbFilter (by linarith : 0 < γ)).eventually
      (gt_mem_nhds (by positivity : 0 < c / (3 * (2 * (ρ : ℝ) + 2))))
    filter_upwards [eventually_pos_smallProbFilter, ht_nn, h1, h2, h3] with p hp hpt hp1 hp2 hp3
    have hfl : (n p : ℝ) ≤ (p : ℝ) ^ (-(γ - δ / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2 :=
      Nat.floor_le (by positivity)
    have hterm1 : (p : ℝ) ^ (-(γ - δ / 2)) ≤ (c / 3) * (p : ℝ) ^ (-γ) := by
      have hid : (p : ℝ) ^ (-(γ - δ / 2)) = (p : ℝ) ^ (δ / 2) * (p : ℝ) ^ (-γ) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      rw [hid]; exact mul_le_mul_of_nonneg_right hp1.le (Real.rpow_pos_of_pos hp _).le
    have hterm2 : 2 * (ρ : ℝ) * t p ≤ (c / 3) * (p : ℝ) ^ (-γ) := by
      rw [Real.norm_of_nonneg hpt, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hp2
      have hmul := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ 2 * (ρ : ℝ))
      have hcoef : 2 * (ρ : ℝ) * (c / (6 * (ρ : ℝ)) * (p : ℝ) ^ (-γ)) =
          (c / 3) * (p : ℝ) ^ (-γ) := by field_simp; ring
      linarith
    have hterm3 : 2 * (ρ : ℝ) + 2 ≤ (c / 3) * (p : ℝ) ^ (-γ) := by
      have hmul := mul_le_mul_of_nonneg_right hp3.le (Real.rpow_pos_of_pos hp (-γ)).le
      have hmul_id : (p : ℝ) ^ γ * (p : ℝ) ^ (-γ) = 1 := by
        rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
      rw [hmul_id] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 * (ρ : ℝ) + 2)
      have hcoef : (2 * (ρ : ℝ) + 2) * (c / (3 * (2 * (ρ : ℝ) + 2)) * (p : ℝ) ^ (-γ)) =
          (c / 3) * (p : ℝ) ^ (-γ) := by field_simp
      linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
    linarith
  have hn1 := eventually_one_le_of_rpow_pos_isLittleO (by linarith : 0 < γ - δ) hn_lb
  have hwhp := withHighProb_crossOriginHitTime_ge_of_periodic_density hρ hn1 (hdens hn_lb hn_ub)
  have hm_hit : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
      ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) ((n p : ℝ) / (2 * (ρ : ℝ)))} := fun p ↦
    measurableSet_ennrealGeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) _
  have hcompl := (withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_hit)).mp hwhp
  refine tendsto_measureReal_zero_of_eventually_subset hcompl ?_
  filter_upwards [eventually_pos_smallProbFilter, ht_nn] with p hp hpt ξ₀ hle hge
  have hfl : (p : ℝ) ^ (-(γ - δ / 2)) + 2 * (ρ : ℝ) * t p + 2 * (ρ : ℝ) + 2 < (n p : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt : t p < (n p : ℝ) / (2 * (ρ : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [Real.rpow_pos_of_pos hp (-(γ - δ / 2))]
  exact not_ennrealLeReal_of_ennrealGeReal_of_lt hlt hge hle

/-- From symmetric-style periodic-density decay on
$p^{-(\gamma - 1/2 - \varepsilon)} \ll n \ll p^{-(\gamma - \varepsilon)}$ for every
$\varepsilon \in (0, 1/2)$ (with $\gamma \ge 1$), concludes `IsLowerPower Z ρ γ`. -/
theorem isLowerPower_of_sym_periodic_density {Z : Set (ℕ × ℕ)} {ρ : ℕ} (hρ : 1 ≤ ρ)
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hdens : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → ∀ {n : unitInterval → ℕ},
      ((fun p : unitInterval ↦ (p : ℝ) ^ (-(γ - 1 / 2 - ε))) =o[smallProbFilter]
        fun p ↦ (n p : ℝ)) →
      ((fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
        fun p ↦ (p : ℝ) ^ (-(γ - ε))) →
      ∀ δ > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | δ * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)})
        smallProbFilter (nhds 0)) :
    IsLowerPower Z ρ γ := by
  rw [isLowerPower_def]
  refine ⟨by linarith, fun ε hε ↦ ?_⟩
  let ε₀ : ℝ := min ε (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le1 : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le2 : ε₀ ≤ 1 / 4 := min_le_right _ _
  let ε' : ℝ := ε₀ / 2
  have hε'_pos : 0 < ε' := half_pos hε₀_pos
  have hε'_lt : ε' < 1 / 2 := by dsimp only [ε']; linarith
  let β : ℝ := γ - 3 / 4 * ε₀
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  let n : unitInterval → ℕ := fun p ↦ ⌊(p : ℝ) ^ (-β)⌋₊
  have htop : Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (-β)) smallProbFilter atTop :=
    tendsto_rpow_neg_atTop_smallProbFilter hβ_pos
  have hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(γ - 1 / 2 - ε'))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ) := by
    have hgap : 0 < β - (γ - 1 / 2 - ε') := by dsimp only [β, ε']; linarith
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter, htop.eventually_ge_atTop 2,
      (tendsto_rpow_pos_zero_smallProbFilter hgap).eventually (gt_mem_nhds (half_pos hc))] with
      p hp hge2 hsmall
    have hfl : (p : ℝ) ^ (-β) / 2 ≤ (n p : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (-β)); dsimp only [n]; linarith
    have hid : (p : ℝ) ^ (-(γ - 1 / 2 - ε')) =
        (p : ℝ) ^ (β - (γ - 1 / 2 - ε')) * (p : ℝ) ^ (-β) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _), hid]
    calc
      (p : ℝ) ^ (β - (γ - 1 / 2 - ε')) * (p : ℝ) ^ (-β)
        ≤ (c / 2) * (p : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_pos_of_pos hp _).le
      _ = c * ((p : ℝ) ^ (-β) / 2) := by ring
      _ ≤ c * (n p : ℝ) := mul_le_mul_of_nonneg_left hfl hc.le
  have hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-(γ - ε')) := by
    have hgap : 0 < (γ - ε') - β := by dsimp only [β, ε']; linarith
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter,
      (tendsto_rpow_pos_zero_smallProbFilter hgap).eventually (gt_mem_nhds hc)] with p hp hsmall
    have hfl : (n p : ℝ) ≤ (p : ℝ) ^ (-β) := Nat.floor_le (Real.rpow_pos_of_pos hp _).le
    have hid : (p : ℝ) ^ (-β) = (p : ℝ) ^ ((γ - ε') - β) * (p : ℝ) ^ (-(γ - ε')) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
    calc
      (n p : ℝ) ≤ (p : ℝ) ^ (-β) := hfl
      _ = (p : ℝ) ^ ((γ - ε') - β) * (p : ℝ) ^ (-(γ - ε')) := hid
      _ ≤ c * (p : ℝ) ^ (-(γ - ε')) :=
          mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_pos_of_pos hp _).le
  have hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p :=
    htop.eventually_ge_atTop 1 |>.mono fun _ h ↦ Nat.le_floor (by simpa using h)
  have hge := stochGe_crossOriginHitTime_of_periodic_density hρ hn1
    (hdens hε'_pos hε'_lt hn_lb hn_ub)
  refine hge.mono_scale ?_
  have hgap2 : 0 < β - (γ - ε₀) := by dsimp only [β]; linarith
  filter_upwards [eventually_pos_smallProbFilter, htop.eventually_ge_atTop 2,
    (tendsto_rpow_pos_zero_smallProbFilter hgap2).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with p hp hge2 hsmall
  have hfl : (p : ℝ) ^ (-β) / 2 ≤ (n p : ℝ) := by
    have := Nat.lt_floor_add_one ((p : ℝ) ^ (-β)); dsimp only [n]; linarith
  have h1 : (p : ℝ) ^ (-(γ - ε)) ≤ (p : ℝ) ^ (-(γ - ε₀)) :=
    Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)
  have hid : (p : ℝ) ^ (-(γ - ε₀)) = (p : ℝ) ^ (β - (γ - ε₀)) * (p : ℝ) ^ (-β) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have h2 : (p : ℝ) ^ (-(γ - ε₀)) ≤ (p : ℝ) ^ (-β) / 2 := by
    rw [hid]
    have := mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_pos_of_pos hp (-β)).le
    linarith
  exact h1.trans (h2.trans hfl)

end DensityAndLowerPower

end Papers.arxiv_2305_04378
