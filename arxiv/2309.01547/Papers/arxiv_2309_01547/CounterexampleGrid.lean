module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_01547.DiracKernelBound
public import Papers.arxiv_2309_01547.DistributionDiscrepancy

import Mathlib.Tactic.FinCases

/-!
# Perturbed Grid Realization of the $4 \times 4$ Signed Dirac Kernel

For parameters $Q, M_{20} \in \mathbb{N}$ satisfying $17 Q < M_{20}$ (with $M_{10} = 2 M_{20}$ and
$M = 20 M_{20}$), this module constructs the periodic point set `counter3Dist hM20 :
PeriodicPointSet 2` obtained from an $M \times M$ uniform grid by deleting $50 Q^2$ grid points
and adding $50 Q^2$ perturbed points realizing the $4 \times 4$ signed Dirac weights `diracWt`.
It proves the shift-local-discrepancy decomposition and the lower bound
$37 Q^2 \le L_\infty[\mathscr{D}]$.

## Main declarations

* `Papers.arxiv_2309_01547.gridM10`, `Papers.arxiv_2309_01547.gridM`,
  `Papers.arxiv_2309_01547.baseMul`: grid scaling constants and base tenth coordinates.
* `Papers.arxiv_2309_01547.AddCell`, `Papers.arxiv_2309_01547.DelCell`,
  `Papers.arxiv_2309_01547.AddIdx`, `Papers.arxiv_2309_01547.DelIdx`: positive and negative
  perturbation index types.
* `Papers.arxiv_2309_01547.gridPt`, `Papers.arxiv_2309_01547.delPt`,
  `Papers.arxiv_2309_01547.addPt`, `Papers.arxiv_2309_01547.counter3Dist`: the perturbed
  $M \times M$ periodic distribution.
* `Papers.arxiv_2309_01547.distLocalDiscrepancy_counter3Dist_shift`: exact local discrepancy
  decomposition for any shift $Z \in \mathbb{R}^2$.
* `Papers.arxiv_2309_01547.linfDiscrepancy_counter3Dist_ge`: lower bound
  $37 Q^2 \le L_\infty[\mathscr{D}]$.

## Source correspondence

Supports the refutation of the literal constant $C_{d,q} = (5/2)^d$ on lines 470–482
(`\label{eq:23}`–`\label{eq:24}`) of M. M. Skriganov, *Discrepancies and their means*,
`arXiv:2309.01547v1`.

## Formalization Notes

See `Papers/arxiv_2309_01547/README.md` (`## Formalization Notes`) for the third statement
discrepancy.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 1. Grid Parameters, Perturbation Indices, and Torus Injectivity -/

/-- Grid scale $M_{10} = 2 M_{20}$ (one-tenth of the grid side length). -/
@[expose] def gridM10 (M20 : ℕ) : ℕ := 2 * M20

/-- Unfolds `gridM10`. -/
theorem gridM10_def (M20 : ℕ) : gridM10 M20 = 2 * M20 := rfl

/-- Grid side length $M = 20 M_{20} = 10 M_{10}$. -/
@[expose] def gridM (M20 : ℕ) : ℕ := 20 * M20

/-- Unfolds `gridM`. -/
theorem gridM_def (M20 : ℕ) : gridM M20 = 20 * M20 := rfl

/-- Relates `gridM M20` to `10 * gridM10 M20`. -/
theorem gridM_eq_ten_mul_gridM10 (M20 : ℕ) : gridM M20 = 10 * gridM10 M20 := by
  rw [gridM_def, gridM10_def]; ring

/-- Integer tenth-numerators $\{0, 5, 8, 9\}$ of the coordinates `diracPts`. -/
def baseMul : Fin 4 → ℕ
  | 0 => 0
  | 1 => 5
  | 2 => 8
  | 3 => 9

/-- Every `baseMul a` is strictly less than $10$. -/
theorem baseMul_lt (a : Fin 4) : baseMul a < 10 := by
  fin_cases a <;> decide

/-- `baseMul a / 10` equals `diracPts a`. -/
theorem baseMul_div_ten (a : Fin 4) : (baseMul a : ℝ) / 10 = diracPts a := by
  fin_cases a <;> simp [baseMul] <;> norm_num

private lemma baseMul_inj : Function.Injective baseMul := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [baseMul]

/-- Positive-weight cell index type ($\sum_{a,b} w_{a,b}^+ = 50$ elements). -/
abbrev AddCell := Σ p : Fin 4 × Fin 4, Fin (diracWt p.1 p.2).toNat

/-- Negative-weight cell index type ($\sum_{a,b} w_{a,b}^- = 50$ elements). -/
abbrev DelCell := Σ p : Fin 4 × Fin 4, Fin (-diracWt p.1 p.2).toNat

/-- Full index type for the $50 Q^2$ added points. -/
abbrev AddIdx (Q : ℕ) := AddCell × Fin Q × Fin Q

/-- Full index type for the $50 Q^2$ deleted grid points. -/
abbrev DelIdx (Q : ℕ) := DelCell × Fin Q × Fin Q

/-- Cardinality of `AddCell` is $50$. -/
theorem card_addCell : Fintype.card AddCell = 50 := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact diracWt_pos_sum

/-- Cardinality of `DelCell` is $50$. -/
theorem card_delCell : Fintype.card DelCell = 50 := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact diracWt_neg_sum

/-- Cardinality of `AddIdx Q` is $50 Q^2$. -/
theorem card_addIdx (Q : ℕ) : Fintype.card (AddIdx Q) = 50 * Q * Q := by
  rw [Fintype.card_prod, Fintype.card_prod, card_addCell, Fintype.card_fin]; ring

/-- Cardinality of `DelIdx Q` is $50 Q^2$. -/
theorem card_delIdx (Q : ℕ) : Fintype.card (DelIdx Q) = 50 * Q * Q := by
  rw [Fintype.card_prod, Fintype.card_prod, card_delCell, Fintype.card_fin]; ring

/-- Uniform $M \times M$ grid point $(p_1 / M, p_2 / M) \in [0, 1)^2$. -/
noncomputable def gridPt (M : ℕ) (p : Fin M × Fin M) : Fin 2 → ℝ :=
  ![(p.1.val : ℝ) / (M : ℝ), (p.2.val : ℝ) / (M : ℝ)]

/-- First grid coordinate index of a deleted point. -/
def delIdx0 {Q M20 : ℕ} (hM20 : 17 * Q < M20) (t : DelIdx Q) : Fin (gridM M20) :=
  ⟨baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val, by
    have h1 := baseMul_lt t.1.1.1
    have h2 := t.2.1.isLt
    dsimp [gridM, gridM10]
    nlinarith⟩

/-- Second grid coordinate index of a deleted point. -/
def delIdx1 {Q M20 : ℕ} (hM20 : 17 * Q < M20) (t : DelIdx Q) : Fin (gridM M20) :=
  ⟨baseMul t.1.1.2 * gridM10 M20 + 17 * t.2.2.val + t.1.2.val, by
    have h1 := baseMul_lt t.1.1.2
    have h2 := t.2.2.isLt
    have hr : t.1.2.val < 17 := t.1.2.isLt.trans_le (by
      have := diracWt_natAbs_le t.1.1.1 t.1.1.2; omega)
    dsimp [gridM, gridM10]
    nlinarith⟩

/-- Coordinates of a deleted grid point in $[0, 1)^2$. -/
noncomputable def delPt {Q M20 : ℕ} (hM20 : 17 * Q < M20) (t : DelIdx Q) : Fin 2 → ℝ :=
  gridPt (gridM M20) (delIdx0 hM20 t, delIdx1 hM20 t)

/-- Coordinates of a half-grid-shifted added point in $[0, 1)^2$. -/
noncomputable def addPt (Q M20 : ℕ) (t : AddIdx Q) : Fin 2 → ℝ :=
  ![((baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val : ℕ) + (1 / 2 : ℝ)) / (gridM M20 : ℝ),
    ((baseMul t.1.1.2 * gridM10 M20 + 17 * t.2.2.val + t.1.2.val : ℕ) + (1 / 2 : ℝ)) /
      (gridM M20 : ℝ)]

/-- Coordinate `0` of `delPt`. -/
theorem delPt_zero {Q M20 : ℕ} (hM20 : 17 * Q < M20) (t : DelIdx Q) :
    delPt hM20 t 0 =
      ((baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val : ℕ) : ℝ) / (gridM M20 : ℝ) := by
  simp [delPt, gridPt, delIdx0]

/-- Coordinate `1` of `delPt`. -/
theorem delPt_one {Q M20 : ℕ} (hM20 : 17 * Q < M20) (t : DelIdx Q) :
    delPt hM20 t 1 =
      ((baseMul t.1.1.2 * gridM10 M20 + 17 * t.2.2.val + t.1.2.val : ℕ) : ℝ) /
        (gridM M20 : ℝ) := by
  simp [delPt, gridPt, delIdx1]

/-- Coordinate `0` of `addPt`. -/
theorem addPt_zero (Q M20 : ℕ) (t : AddIdx Q) :
    addPt Q M20 t 0 =
      (((baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val : ℕ) : ℝ) + (1 / 2 : ℝ)) /
        (gridM M20 : ℝ) := by
  simp [addPt]

/-- Coordinate `1` of `addPt`. -/
theorem addPt_one (Q M20 : ℕ) (t : AddIdx Q) :
    addPt Q M20 t 1 =
      (((baseMul t.1.1.2 * gridM10 M20 + 17 * t.2.2.val + t.1.2.val : ℕ) : ℝ) + (1 / 2 : ℝ)) /
        (gridM M20 : ℝ) := by
  simp [addPt]

private lemma gridPt_mem_Ico {M : ℕ} (hM : 0 < M) (p : Fin M × Fin M) (j : Fin 2) :
    0 ≤ gridPt M p j ∧ gridPt M p j < 1 := by
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  fin_cases j
  · exact ⟨div_nonneg (Nat.cast_nonneg _) hMp.le, (div_lt_one hMp).mpr (Nat.cast_lt.mpr p.1.isLt)⟩
  · exact ⟨div_nonneg (Nat.cast_nonneg _) hMp.le, (div_lt_one hMp).mpr (Nat.cast_lt.mpr p.2.isLt)⟩

private lemma addPt_mem_Ico {Q M20 : ℕ} (hM20 : 17 * Q < M20) (t : AddIdx Q) (j : Fin 2) :
    0 ≤ addPt Q M20 t j ∧ addPt Q M20 t j < 1 := by
  have hMpos : 0 < gridM M20 := by dsimp [gridM]; omega
  have hMR : (0 : ℝ) < (gridM M20 : ℝ) := by exact_mod_cast hMpos
  have hr : t.1.2.val < 17 := t.1.2.isLt.trans_le (by
    have := diracWt_natAbs_le t.1.1.1 t.1.1.2; omega)
  have h1 := baseMul_lt t.1.1.1
  have h2 := baseMul_lt t.1.1.2
  have hu := t.2.1.isLt
  have hv := t.2.2.isLt
  fin_cases j
  · refine ⟨by dsimp [addPt]; positivity, (div_lt_one hMR).mpr ?_⟩
    have hlt : baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val + 1 ≤ gridM M20 := by
      dsimp [gridM, gridM10]; nlinarith
    have hltR : ((baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val : ℕ) : ℝ) + 1 ≤
        (gridM M20 : ℝ) := by exact_mod_cast hlt
    linarith
  · refine ⟨by dsimp [addPt]; positivity, (div_lt_one hMR).mpr ?_⟩
    have hlt : baseMul t.1.1.2 * gridM10 M20 + 17 * t.2.2.val + t.1.2.val + 1 ≤ gridM M20 := by
      dsimp [gridM, gridM10]; nlinarith
    have hltR : ((baseMul t.1.1.2 * gridM10 M20 + 17 * t.2.2.val + t.1.2.val : ℕ) : ℝ) + 1 ≤
        (gridM M20 : ℝ) := by exact_mod_cast hlt
    linarith

private lemma toUnitTorus_gridPt_inj {M : ℕ} (hM : 0 < M) :
    Function.Injective (fun p : Fin M × Fin M ↦ toUnitTorus (gridPt M p)) := by
  intro p₁ p₂ h
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [toUnitTorus_eq_iff_fract_eq] at h
  have h0 := h 0
  have h1 := h 1
  rw [Int.fract_eq_self.mpr (gridPt_mem_Ico hM p₁ 0),
    Int.fract_eq_self.mpr (gridPt_mem_Ico hM p₂ 0)] at h0
  rw [Int.fract_eq_self.mpr (gridPt_mem_Ico hM p₁ 1),
    Int.fract_eq_self.mpr (gridPt_mem_Ico hM p₂ 1)] at h1
  dsimp [gridPt] at h0 h1
  rw [div_eq_div_iff hMp.ne' hMp.ne'] at h0 h1
  have h0' : (p₁.1.val : ℝ) = (p₂.1.val : ℝ) := mul_right_cancel₀ hMp.ne' h0
  have h1' : (p₁.2.val : ℝ) = (p₂.2.val : ℝ) := mul_right_cancel₀ hMp.ne' h1
  have hp1 : p₁.1 = p₂.1 := Fin.ext (by exact_mod_cast h0')
  have hp2 : p₁.2 = p₂.2 := Fin.ext (by exact_mod_cast h1')
  exact Prod.ext hp1 hp2

private lemma nat_block_eq {B b₁ b₂ x₁ x₂ : ℕ} (hx₁ : x₁ < B) (hx₂ : x₂ < B)
    (h : b₁ * B + x₁ = b₂ * B + x₂) : b₁ = b₂ ∧ x₁ = x₂ := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hx₁
  have h1 : (B * b₁ + x₁) / B = (B * b₂ + x₂) / B := by
    simpa only [mul_comm B] using congrArg (· / B) h
  have h2 : (B * b₁ + x₁) % B = (B * b₂ + x₂) % B := by
    simpa only [mul_comm B] using congrArg (· % B) h
  rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt hx₁, Nat.div_eq_of_lt hx₂,
    add_zero, add_zero] at h1
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at h2
  exact ⟨h1, h2⟩

private lemma delIdx_ext {Q : ℕ} {t₁ t₂ : DelIdx Q}
    (ha : t₁.1.1.1 = t₂.1.1.1) (hb : t₁.1.1.2 = t₂.1.1.2)
    (hr : t₁.1.2.val = t₂.1.2.val) (hu : t₁.2.1 = t₂.2.1) (hv : t₁.2.2 = t₂.2.2) :
    t₁ = t₂ := by
  rcases t₁ with ⟨⟨⟨a₁, b₁⟩, r₁⟩, u₁, v₁⟩
  rcases t₂ with ⟨⟨⟨a₂, b₂⟩, r₂⟩, u₂, v₂⟩
  dsimp at ha hb hr hu hv
  subst ha; subst hb; subst hu; subst hv
  congr 1; congr 1; exact Fin.ext hr

private lemma addIdx_ext {Q : ℕ} {t₁ t₂ : AddIdx Q}
    (ha : t₁.1.1.1 = t₂.1.1.1) (hb : t₁.1.1.2 = t₂.1.1.2)
    (hr : t₁.1.2.val = t₂.1.2.val) (hu : t₁.2.1 = t₂.2.1) (hv : t₁.2.2 = t₂.2.2) :
    t₁ = t₂ := by
  rcases t₁ with ⟨⟨⟨a₁, b₁⟩, r₁⟩, u₁, v₁⟩
  rcases t₂ with ⟨⟨⟨a₂, b₂⟩, r₂⟩, u₂, v₂⟩
  dsimp at ha hb hr hu hv
  subst ha; subst hb; subst hu; subst hv
  congr 1; congr 1; exact Fin.ext hr

private lemma toUnitTorus_delPt_inj {Q M20 : ℕ} (hM20 : 17 * Q < M20) :
    Function.Injective (fun t : DelIdx Q ↦ toUnitTorus (delPt hM20 t)) := by
  intro t₁ t₂ h
  have hMpos : 0 < gridM M20 := by dsimp [gridM]; omega
  have hg := toUnitTorus_gridPt_inj hMpos h
  have h0 : (delIdx0 hM20 t₁).val = (delIdx0 hM20 t₂).val := congrArg (fun p ↦ p.1.val) hg
  have h1 : (delIdx1 hM20 t₁).val = (delIdx1 hM20 t₂).val := congrArg (fun p ↦ p.2.val) hg
  dsimp [delIdx0] at h0
  dsimp [delIdx1] at h1
  have hr₁ : t₁.1.2.val < 17 := t₁.1.2.isLt.trans_le (by
    have := diracWt_natAbs_le t₁.1.1.1 t₁.1.1.2; omega)
  have hr₂ : t₂.1.2.val < 17 := t₂.1.2.isLt.trans_le (by
    have := diracWt_natAbs_le t₂.1.1.1 t₂.1.1.2; omega)
  have hu₁ : 17 * t₁.2.1.val < gridM10 M20 := by
    have := t₁.2.1.isLt; dsimp [gridM10]; nlinarith
  have hu₂ : 17 * t₂.2.1.val < gridM10 M20 := by
    have := t₂.2.1.isLt; dsimp [gridM10]; nlinarith
  have hv₁ : 17 * t₁.2.2.val + t₁.1.2.val < gridM10 M20 := by
    have := t₁.2.2.isLt; dsimp [gridM10]; nlinarith
  have hv₂ : 17 * t₂.2.2.val + t₂.1.2.val < gridM10 M20 := by
    have := t₂.2.2.isLt; dsimp [gridM10]; nlinarith
  obtain ⟨ha_mul, hu_mul⟩ := nat_block_eq hu₁ hu₂ h0
  have h1' : baseMul t₁.1.1.2 * gridM10 M20 + (17 * t₁.2.2.val + t₁.1.2.val) =
      baseMul t₂.1.1.2 * gridM10 M20 + (17 * t₂.2.2.val + t₂.1.2.val) := by
    simpa only [add_assoc] using h1
  obtain ⟨hb_mul, hvr⟩ := nat_block_eq hv₁ hv₂ h1'
  obtain ⟨hv_eq, hr_eq⟩ := nat_block_eq hr₁ hr₂ (by simpa only [mul_comm 17] using hvr)
  exact delIdx_ext (baseMul_inj ha_mul) (baseMul_inj hb_mul) hr_eq
    (Fin.ext (by omega)) (Fin.ext hv_eq)

private lemma toUnitTorus_addPt_inj {Q M20 : ℕ} (hM20 : 17 * Q < M20) :
    Function.Injective (fun t : AddIdx Q ↦ toUnitTorus (addPt Q M20 t)) := by
  intro t₁ t₂ h
  have hMpos : 0 < gridM M20 := by dsimp [gridM]; omega
  have hMR : (0 : ℝ) < (gridM M20 : ℝ) := by exact_mod_cast hMpos
  rw [toUnitTorus_eq_iff_fract_eq] at h
  have h0 := h 0
  have h1 := h 1
  rw [Int.fract_eq_self.mpr (addPt_mem_Ico hM20 t₁ 0),
    Int.fract_eq_self.mpr (addPt_mem_Ico hM20 t₂ 0)] at h0
  rw [Int.fract_eq_self.mpr (addPt_mem_Ico hM20 t₁ 1),
    Int.fract_eq_self.mpr (addPt_mem_Ico hM20 t₂ 1)] at h1
  dsimp [addPt] at h0 h1
  rw [div_eq_div_iff hMR.ne' hMR.ne'] at h0 h1
  have h0' : ((baseMul t₁.1.1.1 * gridM10 M20 + 17 * t₁.2.1.val : ℕ) : ℝ) =
      ((baseMul t₂.1.1.1 * gridM10 M20 + 17 * t₂.2.1.val : ℕ) : ℝ) := by
    linarith [mul_right_cancel₀ hMR.ne' h0]
  have h1' : ((baseMul t₁.1.1.2 * gridM10 M20 + 17 * t₁.2.2.val + t₁.1.2.val : ℕ) : ℝ) =
      ((baseMul t₂.1.1.2 * gridM10 M20 + 17 * t₂.2.2.val + t₂.1.2.val : ℕ) : ℝ) := by
    linarith [mul_right_cancel₀ hMR.ne' h1]
  have h0N : baseMul t₁.1.1.1 * gridM10 M20 + 17 * t₁.2.1.val =
      baseMul t₂.1.1.1 * gridM10 M20 + 17 * t₂.2.1.val := by exact_mod_cast h0'
  have h1N : baseMul t₁.1.1.2 * gridM10 M20 + 17 * t₁.2.2.val + t₁.1.2.val =
      baseMul t₂.1.1.2 * gridM10 M20 + 17 * t₂.2.2.val + t₂.1.2.val := by exact_mod_cast h1'
  have hr₁ : t₁.1.2.val < 17 := t₁.1.2.isLt.trans_le (by
    have := diracWt_natAbs_le t₁.1.1.1 t₁.1.1.2; omega)
  have hr₂ : t₂.1.2.val < 17 := t₂.1.2.isLt.trans_le (by
    have := diracWt_natAbs_le t₂.1.1.1 t₂.1.1.2; omega)
  have hu₁ : 17 * t₁.2.1.val < gridM10 M20 := by
    have := t₁.2.1.isLt; dsimp [gridM10]; nlinarith
  have hu₂ : 17 * t₂.2.1.val < gridM10 M20 := by
    have := t₂.2.1.isLt; dsimp [gridM10]; nlinarith
  have hv₁ : 17 * t₁.2.2.val + t₁.1.2.val < gridM10 M20 := by
    have := t₁.2.2.isLt; dsimp [gridM10]; nlinarith
  have hv₂ : 17 * t₂.2.2.val + t₂.1.2.val < gridM10 M20 := by
    have := t₂.2.2.isLt; dsimp [gridM10]; nlinarith
  obtain ⟨ha_mul, hu_mul⟩ := nat_block_eq hu₁ hu₂ h0N
  have h1N' : baseMul t₁.1.1.2 * gridM10 M20 + (17 * t₁.2.2.val + t₁.1.2.val) =
      baseMul t₂.1.1.2 * gridM10 M20 + (17 * t₂.2.2.val + t₂.1.2.val) := by
    simpa only [add_assoc] using h1N
  obtain ⟨hb_mul, hvr⟩ := nat_block_eq hv₁ hv₂ h1N'
  obtain ⟨hv_eq, hr_eq⟩ := nat_block_eq hr₁ hr₂ (by simpa only [mul_comm 17] using hvr)
  exact addIdx_ext (baseMul_inj ha_mul) (baseMul_inj hb_mul) hr_eq
    (Fin.ext (by omega)) (Fin.ext hv_eq)

private lemma toUnitTorus_gridPt_ne_addPt {Q M20 : ℕ} (hM20 : 17 * Q < M20)
    (p : Fin (gridM M20) × Fin (gridM M20)) (t : AddIdx Q) :
    toUnitTorus (gridPt (gridM M20) p) ≠ toUnitTorus (addPt Q M20 t) := by
  intro h
  have hMpos : 0 < gridM M20 := by dsimp [gridM]; omega
  have hMR : (0 : ℝ) < (gridM M20 : ℝ) := by exact_mod_cast hMpos
  rw [toUnitTorus_eq_iff_fract_eq] at h
  have h0 := h 0
  rw [Int.fract_eq_self.mpr (gridPt_mem_Ico hMpos p 0),
    Int.fract_eq_self.mpr (addPt_mem_Ico hM20 t 0)] at h0
  dsimp [gridPt, addPt] at h0
  rw [div_eq_div_iff hMR.ne' hMR.ne'] at h0
  have heq : (p.1.val : ℝ) = ((baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val : ℕ) : ℝ) + 1 / 2 :=
    mul_right_cancel₀ hMR.ne' h0
  have heq2 : ((2 * p.1.val : ℕ) : ℝ) =
      ((2 * (baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val) + 1 : ℕ) : ℝ) := by
    push_cast at heq ⊢; linarith
  have heqN : 2 * p.1.val = 2 * (baseMul t.1.1.1 * gridM10 M20 + 17 * t.2.1.val) + 1 := by
    exact_mod_cast heq2
  omega

/-! ### 2. Perturbed Periodic Distribution, Shift Decomposition, and $L_\infty$ Lower Bound -/

private noncomputable def gridTorus (M : ℕ) [DecidableEq (UnitAddTorus (Fin 2))] :
    Finset (UnitAddTorus (Fin 2)) :=
  Finset.univ.image (fun p : Fin M × Fin M ↦ toUnitTorus (gridPt M p))

private noncomputable def delTorus {Q M20 : ℕ} (hM20 : 17 * Q < M20)
    [DecidableEq (UnitAddTorus (Fin 2))] :
    Finset (UnitAddTorus (Fin 2)) :=
  Finset.univ.image (fun t : DelIdx Q ↦ toUnitTorus (delPt hM20 t))

private noncomputable def addTorus (Q M20 : ℕ) [DecidableEq (UnitAddTorus (Fin 2))] :
    Finset (UnitAddTorus (Fin 2)) :=
  Finset.univ.image (fun t : AddIdx Q ↦ toUnitTorus (addPt Q M20 t))

/-- Perturbed $M \times M$ periodic point distribution on $\mathbb{R}^2$ realizing the
$4 \times 4$ signed Dirac weights `diracWt`. -/
noncomputable def counter3Dist {Q M20 : ℕ} (hM20 : 17 * Q < M20) : PeriodicPointSet 2 := by
  classical
  exact PeriodicPointSet.ofFinsetTorus
    ((gridTorus (gridM M20) \ delTorus hM20) ∪ addTorus Q M20)

private lemma delTorus_subset_gridTorus {Q M20 : ℕ} (hM20 : 17 * Q < M20)
    [DecidableEq (UnitAddTorus (Fin 2))] :
    delTorus hM20 ⊆ gridTorus (gridM M20) := by
  intro z hz
  rw [delTorus, Finset.mem_image] at hz
  rcases hz with ⟨t, _, rfl⟩
  rw [gridTorus, Finset.mem_image]
  exact ⟨(delIdx0 hM20 t, delIdx1 hM20 t), Finset.mem_univ _, rfl⟩

private lemma disjoint_grid_sdiff_addTorus {Q M20 : ℕ} (hM20 : 17 * Q < M20)
    [DecidableEq (UnitAddTorus (Fin 2))] :
    Disjoint (gridTorus (gridM M20) \ delTorus hM20) (addTorus Q M20) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have hz1' := (Finset.mem_sdiff.mp hz1).1
  rw [gridTorus, Finset.mem_image] at hz1'
  rw [addTorus, Finset.mem_image] at hz2
  rcases hz1' with ⟨p, _, rfl⟩
  rcases hz2 with ⟨t, _, ht⟩
  exact toUnitTorus_gridPt_ne_addPt hM20 p t ht.symm

/-- Residue set of `counter3Dist hM20` is nonempty. -/
theorem counter3Dist_residues_nonempty {Q M20 : ℕ} (hM20 : 17 * Q < M20) :
    (counter3Dist hM20).residues.Nonempty := by
  classical
  have hMpos : 0 < gridM M20 := by dsimp [gridM]; omega
  have hcard_g : (gridTorus (gridM M20)).card = (gridM M20) ^ 2 := by
    rw [gridTorus, Finset.card_image_of_injective _ (toUnitTorus_gridPt_inj hMpos),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have hcard_d : (delTorus hM20).card = 50 * Q * Q := by
    rw [delTorus, Finset.card_image_of_injective _ (toUnitTorus_delPt_inj hM20),
      Finset.card_univ, card_delIdx]
  have hlt : 50 * Q * Q < (gridM M20) ^ 2 := by
    rw [gridM_def]; nlinarith
  have hpos : 0 < (gridTorus (gridM M20) \ delTorus hM20).card := by
    have := Finset.card_sdiff_add_card_inter (gridTorus (gridM M20)) (delTorus hM20)
    have hle : (gridTorus (gridM M20) ∩ delTorus hM20).card ≤ (delTorus hM20).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  refine ⟨z, ?_⟩
  have hres : (counter3Dist hM20).residues =
      (gridTorus (gridM M20) \ delTorus hM20) ∪ addTorus Q M20 := by
    dsimp [counter3Dist]
    exact PeriodicPointSet.residues_ofFinsetTorus _
  rw [hres]
  exact Finset.mem_union_left _ hz

private lemma sum_residues_counter3Dist {Q M20 : ℕ} (hM20 : 17 * Q < M20)
    (g : UnitAddTorus (Fin 2) → ℝ) :
    ∑ z ∈ (counter3Dist hM20).residues, g z =
      (∑ p : Fin (gridM M20) × Fin (gridM M20), g (toUnitTorus (gridPt (gridM M20) p))) -
        (∑ t : DelIdx Q, g (toUnitTorus (delPt hM20 t))) +
        (∑ t : AddIdx Q, g (toUnitTorus (addPt Q M20 t))) := by
  classical
  have hMpos : 0 < gridM M20 := by dsimp [gridM]; omega
  have hres : (counter3Dist hM20).residues =
      (gridTorus (gridM M20) \ delTorus hM20) ∪ addTorus Q M20 := by
    dsimp [counter3Dist]
    exact PeriodicPointSet.residues_ofFinsetTorus _
  rw [hres, Finset.sum_union (disjoint_grid_sdiff_addTorus hM20)]
  have hsdiff : ∑ z ∈ gridTorus (gridM M20) \ delTorus hM20, g z =
      (∑ z ∈ gridTorus (gridM M20), g z) - ∑ z ∈ delTorus hM20, g z :=
    eq_sub_of_add_eq (Finset.sum_sdiff (delTorus_subset_gridTorus hM20))
  rw [hsdiff, gridTorus, delTorus, addTorus,
    Finset.sum_image (fun p₁ _ p₂ _ h ↦ toUnitTorus_gridPt_inj hMpos h),
    Finset.sum_image (fun t₁ _ t₂ _ h ↦ toUnitTorus_delPt_inj hM20 h),
    Finset.sum_image (fun t₁ _ t₂ _ h ↦ toUnitTorus_addPt_inj hM20 h)]

/-- Exact decomposition of `distLocalDiscrepancy ((counter3Dist hM20).shift Z) Y` into the
$M \times M$ grid discrepancy and the positive/negative perturbation sums. -/
theorem distLocalDiscrepancy_counter3Dist_shift {Q M20 : ℕ} (hM20 : 17 * Q < M20)
    (Z Y : Fin 2 → ℝ) :
    distLocalDiscrepancy ((counter3Dist hM20).shift Z) Y =
      ((∑ i : Fin (gridM M20), fractBoxInd ((i.val : ℝ) / (gridM M20 : ℝ) + Z 0) (Y 0)) *
        (∑ j : Fin (gridM M20), fractBoxInd ((j.val : ℝ) / (gridM M20 : ℝ) + Z 1) (Y 1)) -
        (gridM M20 : ℝ) ^ 2 * (Y 0 * Y 1)) +
      ((∑ t : AddIdx Q, fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) *
          fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1)) -
        ∑ t : DelIdx Q, fractBoxInd (delPt hM20 t 0 + Z 0) (Y 0) *
          fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1)) := by
  classical
  rw [PeriodicPointSet.shift_def, distLocalDiscrepancy_torusShift, sum_residues_counter3Dist]
  have hterm (X : Fin 2 → ℝ) :
      torusPointDiscrepancy (toUnitTorus X + toUnitTorus Z) Y =
        fractBoxInd (X 0 + Z 0) (Y 0) * fractBoxInd (X 1 + Z 1) (Y 1) - Y 0 * Y 1 := by
    rw [← map_add, torusPointDiscrepancy_toUnitTorus, pointDiscrepancy_def, boxInd_def,
      partialBoxInd_def, boxVol_def, partialBoxVol_def, Fin.prod_univ_two, Fin.prod_univ_two]
    simp
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hgrid : ∑ p : Fin (gridM M20) × Fin (gridM M20),
        fractBoxInd (gridPt (gridM M20) p 0 + Z 0) (Y 0) *
          fractBoxInd (gridPt (gridM M20) p 1 + Z 1) (Y 1) =
      (∑ i : Fin (gridM M20), fractBoxInd ((i.val : ℝ) / (gridM M20 : ℝ) + Z 0) (Y 0)) *
        (∑ j : Fin (gridM M20), fractBoxInd ((j.val : ℝ) / (gridM M20 : ℝ) + Z 1) (Y 1)) := by
    rw [Fintype.sum_prod_type]
    simp only [gridPt, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hcard_g : (∑ _ : Fin (gridM M20) × Fin (gridM M20), (Y 0 * Y 1 : ℝ)) =
      (gridM M20 : ℝ) ^ 2 * (Y 0 * Y 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hcard_d : (∑ _ : DelIdx Q, (Y 0 * Y 1 : ℝ)) = (50 * (Q : ℝ) ^ 2) * (Y 0 * Y 1) := by
    rw [Finset.sum_const, Finset.card_univ, card_delIdx, nsmul_eq_mul]; push_cast; ring
  have hcard_a : (∑ _ : AddIdx Q, (Y 0 * Y 1 : ℝ)) = (50 * (Q : ℝ) ^ 2) * (Y 0 * Y 1) := by
    rw [Finset.sum_const, Finset.card_univ, card_addIdx, nsmul_eq_mul]; push_cast; ring
  rw [hgrid, hcard_g, hcard_d, hcard_a]
  ring

private lemma fractBoxInd_block_lt_17_20 {Q M20 : ℕ} (hM20 : 17 * Q < M20)
    (a : Fin 4) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 17 * (Q : ℝ)) :
    fractBoxInd (((baseMul a * gridM10 M20 : ℕ) : ℝ) / (gridM M20 : ℝ) +
        s / (gridM M20 : ℝ)) (17 / 20) =
      if a.val < 3 then 1 else 0 := by
  have hM20p : (0 : ℝ) < (M20 : ℝ) := by exact_mod_cast (by omega : 0 < M20)
  have hs_lt : s < (M20 : ℝ) := hs.trans (by exact_mod_cast hM20)
  have hbase : ((baseMul a * gridM10 M20 : ℕ) : ℝ) / (gridM M20 : ℝ) = (baseMul a : ℝ) / 10 := by
    dsimp [gridM, gridM10]; push_cast; field_simp [hM20p.ne']; ring
  have hs_div0 : 0 ≤ s / (gridM M20 : ℝ) := div_nonneg hs0 (by dsimp [gridM]; positivity)
  have hs_div1 : s / (gridM M20 : ℝ) < 1 / 20 := by
    dsimp [gridM]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [hbase]
  fin_cases a <;> dsimp [baseMul] at * <;> norm_num at *
  · have hfr : Int.fract (s / (gridM M20 : ℝ)) = s / (gridM M20 : ℝ) :=
      Int.fract_eq_self.mpr ⟨hs_div0, by linarith⟩
    simpa only [zero_add] using fractBoxInd_of_lt (by rw [hfr]; linarith)
  · have hfr : Int.fract ((1 : ℝ) / 2 + s / (gridM M20 : ℝ)) =
        (1 : ℝ) / 2 + s / (gridM M20 : ℝ) :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    exact fractBoxInd_of_lt (by rw [hfr]; linarith)
  · have hfr : Int.fract ((4 : ℝ) / 5 + s / (gridM M20 : ℝ)) =
        (4 : ℝ) / 5 + s / (gridM M20 : ℝ) :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    exact fractBoxInd_of_lt (by rw [hfr]; linarith)
  · have hfr : Int.fract ((9 : ℝ) / 10 + s / (gridM M20 : ℝ)) =
        (9 : ℝ) / 10 + s / (gridM M20 : ℝ) :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    exact fractBoxInd_of_le (by rw [hfr]; linarith)

private lemma sum_addIdx_upper3 (Q : ℕ) :
    ∑ t : AddIdx Q, (if t.1.1.1.val < 3 ∧ t.1.1.2.val < 3 then (1 : ℝ) else 0) =
      (Q : ℝ) ^ 2 * ∑ p : Fin 4 × Fin 4,
        if p.1.val < 3 ∧ p.2.val < 3 then ((diracWt p.1 p.2).toNat : ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hcell (c : AddCell) :
      (∑ _ : Fin Q × Fin Q,
        (if c.1.1.val < 3 ∧ c.1.2.val < 3 then (1 : ℝ) else 0)) =
        (Q : ℝ) ^ 2 * (if c.1.1.val < 3 ∧ c.1.2.val < 3 then (1 : ℝ) else 0) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp_rw [hcell, ← Finset.mul_sum, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1.val < 3 ∧ p.2.val < 3
  · simp [hp]
  · simp [hp]

private lemma sum_delIdx_upper3 (Q : ℕ) :
    ∑ t : DelIdx Q, (if t.1.1.1.val < 3 ∧ t.1.1.2.val < 3 then (1 : ℝ) else 0) =
      (Q : ℝ) ^ 2 * ∑ p : Fin 4 × Fin 4,
        if p.1.val < 3 ∧ p.2.val < 3 then ((-diracWt p.1 p.2).toNat : ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hcell (c : DelCell) :
      (∑ _ : Fin Q × Fin Q,
        (if c.1.1.val < 3 ∧ c.1.2.val < 3 then (1 : ℝ) else 0)) =
        (Q : ℝ) ^ 2 * (if c.1.1.val < 3 ∧ c.1.2.val < 3 then (1 : ℝ) else 0) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp_rw [hcell, ← Finset.mul_sum, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1.val < 3 ∧ p.2.val < 3
  · simp [hp]
  · simp [hp]

/-- Exact evaluation $L[\mathscr{D}, (17/20, 17/20)] = 37 Q^2$ and resulting $L_\infty$ lower
bound $37 Q^2 \le L_\infty[\mathscr{D}]$. -/
theorem linfDiscrepancy_counter3Dist_ge {Q M20 : ℕ} (hM20 : 17 * Q < M20) :
    37 * (Q : ℝ) ^ 2 ≤ linfDiscrepancy (counter3Dist hM20) := by
  have hMpos : 0 < gridM M20 := by dsimp [gridM]; omega
  have hMR : (0 : ℝ) < (gridM M20 : ℝ) := by exact_mod_cast hMpos
  have hval : distLocalDiscrepancy (counter3Dist hM20) ![17 / 20, 17 / 20] = 37 * (Q : ℝ) ^ 2 := by
    have h0 := distLocalDiscrepancy_counter3Dist_shift hM20 0 ![17 / 20, 17 / 20]
    rw [PeriodicPointSet.shift_zero] at h0
    rw [h0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero]
    have hgrid1 : ∑ i : Fin (gridM M20), fractBoxInd ((i.val : ℝ) / (gridM M20 : ℝ)) (17 / 20) =
        (17 / 20 : ℝ) * (gridM M20 : ℝ) := by
      have hm : 17 * M20 ≤ gridM M20 := by dsimp [gridM]; omega
      have hsplit (i : Fin (gridM M20)) :
          fractBoxInd ((i.val : ℝ) / (gridM M20 : ℝ)) (17 / 20) =
            if i.val < 17 * M20 then 1 else 0 := by
        have hi0 : 0 ≤ (i.val : ℝ) / (gridM M20 : ℝ) := div_nonneg (Nat.cast_nonneg _) hMR.le
        have hi1 : (i.val : ℝ) / (gridM M20 : ℝ) < 1 :=
          (div_lt_one hMR).mpr (Nat.cast_lt.mpr i.isLt)
        rw [fractBoxInd_def, Int.fract_eq_self.mpr ⟨hi0, hi1⟩]
        by_cases hi : i.val < 17 * M20
        · have hlt : (i.val : ℝ) / (gridM M20 : ℝ) < 17 / 20 := by
            have : (i.val : ℝ) < 17 * (M20 : ℝ) := by exact_mod_cast hi
            dsimp [gridM]; push_cast
            rw [div_lt_div_iff₀ (by exact_mod_cast hMpos) (by norm_num)]
            linarith
          rw [ite_eq_left hlt, ite_eq_left hi]
        · have hle : (17 / 20 : ℝ) ≤ (i.val : ℝ) / (gridM M20 : ℝ) := by
            have : 17 * (M20 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast not_lt.mp hi
            dsimp [gridM]; push_cast
            rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hMpos)]
            linarith
          rw [ite_eq_right (not_lt.mpr hle), ite_eq_right hi]
      simp_rw [hsplit]
      have hcard :
          (Finset.univ.filter fun i : Fin (gridM M20) ↦ i.val < 17 * M20).card = 17 * M20 := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        have himg : (Finset.univ.filter fun i : Fin (gridM M20) ↦ i.val < 17 * M20).image
            Fin.val = Finset.range (17 * M20) := by
          ext n
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨i, hi, hin⟩ ↦ hin ▸ hi, fun hn ↦ ⟨⟨n, hn.trans_le hm⟩, hn, rfl⟩⟩
        rw [himg, Finset.card_range]
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      dsimp [gridM]; push_cast; ring
    have hgrid0 : (∑ i : Fin (gridM M20), fractBoxInd ((i.val : ℝ) / (gridM M20 : ℝ)) (17 / 20)) *
        (∑ j : Fin (gridM M20), fractBoxInd ((j.val : ℝ) / (gridM M20 : ℝ)) (17 / 20)) -
        (gridM M20 : ℝ) ^ 2 * (17 / 20 * (17 / 20)) = 0 := by
      rw [hgrid1]; ring
    have hadd_pt (t : AddIdx Q) :
        fractBoxInd (addPt Q M20 t 0) (17 / 20) * fractBoxInd (addPt Q M20 t 1) (17 / 20) =
          if t.1.1.1.val < 3 ∧ t.1.1.2.val < 3 then 1 else 0 := by
      have h0 : addPt Q M20 t 0 =
          ((baseMul t.1.1.1 * gridM10 M20 : ℕ) : ℝ) / (gridM M20 : ℝ) +
            ((17 * (t.2.1.val : ℝ) + 1 / 2) / (gridM M20 : ℝ)) := by
        dsimp [addPt]; push_cast; ring
      have h1 : addPt Q M20 t 1 =
          ((baseMul t.1.1.2 * gridM10 M20 : ℕ) : ℝ) / (gridM M20 : ℝ) +
            ((17 * (t.2.2.val : ℝ) + (t.1.2.val : ℝ) + 1 / 2) / (gridM M20 : ℝ)) := by
        dsimp [addPt]; push_cast; ring
      have hs0 : 17 * (t.2.1.val : ℝ) + 1 / 2 < 17 * (Q : ℝ) := by
        have : (t.2.1.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast t.2.1.isLt
        linarith
      have hs1 : 17 * (t.2.2.val : ℝ) + (t.1.2.val : ℝ) + 1 / 2 < 17 * (Q : ℝ) := by
        have hv : (t.2.2.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast t.2.2.isLt
        have hr : (t.1.2.val : ℝ) ≤ 16 := by
          have : t.1.2.val < 17 := t.1.2.isLt.trans_le (by
            have := diracWt_natAbs_le t.1.1.1 t.1.1.2; omega)
          exact_mod_cast Nat.le_of_lt_succ this
        linarith
      rw [h0, h1, fractBoxInd_block_lt_17_20 hM20 t.1.1.1 (by positivity) hs0,
        fractBoxInd_block_lt_17_20 hM20 t.1.1.2 (by positivity) hs1]
      by_cases h1c : t.1.1.1.val < 3 <;> by_cases h2c : t.1.1.2.val < 3 <;> simp [h1c, h2c]
    have hdel_pt (t : DelIdx Q) :
        fractBoxInd (delPt hM20 t 0) (17 / 20) * fractBoxInd (delPt hM20 t 1) (17 / 20) =
          if t.1.1.1.val < 3 ∧ t.1.1.2.val < 3 then 1 else 0 := by
      have h0 : delPt hM20 t 0 =
          ((baseMul t.1.1.1 * gridM10 M20 : ℕ) : ℝ) / (gridM M20 : ℝ) +
            ((17 * (t.2.1.val : ℝ)) / (gridM M20 : ℝ)) := by
        dsimp [delPt, gridPt, delIdx0]; push_cast; ring
      have h1 : delPt hM20 t 1 =
          ((baseMul t.1.1.2 * gridM10 M20 : ℕ) : ℝ) / (gridM M20 : ℝ) +
            ((17 * (t.2.2.val : ℝ) + (t.1.2.val : ℝ)) / (gridM M20 : ℝ)) := by
        dsimp [delPt, gridPt, delIdx1]; push_cast; ring
      have hs0 : 17 * (t.2.1.val : ℝ) < 17 * (Q : ℝ) := by
        have : (t.2.1.val : ℝ) < (Q : ℝ) := by exact_mod_cast t.2.1.isLt
        linarith
      have hs1 : 17 * (t.2.2.val : ℝ) + (t.1.2.val : ℝ) < 17 * (Q : ℝ) := by
        have hv : (t.2.2.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast t.2.2.isLt
        have hr : (t.1.2.val : ℝ) < 17 := by
          exact_mod_cast t.1.2.isLt.trans_le (by
            have := diracWt_natAbs_le t.1.1.1 t.1.1.2; omega)
        linarith
      rw [h0, h1, fractBoxInd_block_lt_17_20 hM20 t.1.1.1 (by positivity) hs0,
        fractBoxInd_block_lt_17_20 hM20 t.1.1.2 (by positivity) hs1]
      by_cases h1c : t.1.1.1.val < 3 <;> by_cases h2c : t.1.1.2.val < 3 <;> simp [h1c, h2c]
    have hwt_sub : (∑ p : Fin 4 × Fin 4,
          if p.1.val < 3 ∧ p.2.val < 3 then ((diracWt p.1 p.2).toNat : ℝ) else 0) -
        (∑ p : Fin 4 × Fin 4,
          if p.1.val < 3 ∧ p.2.val < 3 then ((-diracWt p.1 p.2).toNat : ℝ) else 0) = 37 := by
      have hterm_eq (p : Fin 4 × Fin 4) :
          (if p.1.val < 3 ∧ p.2.val < 3 then ((diracWt p.1 p.2).toNat : ℝ) else 0) -
            (if p.1.val < 3 ∧ p.2.val < 3 then ((-diracWt p.1 p.2).toNat : ℝ) else 0) =
            ((if p.1.val < 3 ∧ p.2.val < 3 then diracWt p.1 p.2 else 0 : ℤ) : ℝ) := by
        by_cases hp : p.1.val < 3 ∧ p.2.val < 3
        · simp only [hp]
          exact_mod_cast (by omega : ((diracWt p.1 p.2).toNat : ℤ) -
            ((-diracWt p.1 p.2).toNat : ℤ) = diracWt p.1 p.2)
        · simp [hp]
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm_eq, ← Int.cast_sum]
      have hz : ∑ p : Fin 4 × Fin 4,
          (if p.1.val < 3 ∧ p.2.val < 3 then diracWt p.1 p.2 else 0) = 37 := by
        rw [Fintype.sum_prod_type]
        calc ∑ a : Fin 4, ∑ b : Fin 4, (if a.val < 3 ∧ b.val < 3 then diracWt a b else 0)
            = ∑ a : Fin 3, ∑ b : Fin 3, diracWt a.castSucc b.castSucc := by decide
          _ = 37 := diracWt_upper3_sum
      exact_mod_cast hz
    simp_rw [hadd_pt, hdel_pt]
    rw [hgrid0, zero_add, sum_addIdx_upper3, sum_delIdx_upper3, ← mul_sub, hwt_sub]
    ring
  let Y : Fin 2 → ℝ := ![17 / 20, 17 / 20]
  have hY : Y ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [Y], fun i ↦ by fin_cases i <;> norm_num [Y]⟩
  calc 37 * (Q : ℝ) ^ 2 = |distLocalDiscrepancy (counter3Dist hM20) Y| := by
        rw [hval, abs_of_nonneg (by positivity)]
    _ ≤ linfDiscrepancy (counter3Dist hM20) :=
        abs_distLocalDiscrepancy_le_linfDiscrepancy (counter3Dist hM20) hY

end Papers.arxiv_2309_01547
