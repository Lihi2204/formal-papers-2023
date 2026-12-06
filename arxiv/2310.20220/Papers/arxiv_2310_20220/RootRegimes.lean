module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Akihiro Narimatsu, "A Spectral
   Analysis of The Correlated Random Walk", arXiv:2310.20220, https://arxiv.org/abs/2310.20220.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_20220.SubspaceSpectrum

/-!
# Quadratic Eigenvalue Roots and Regime Analysis (`Figures 1 & 2` and `Assumption 4.3`)

This module formalizes the second half of Section 4.1 (including `Eqs. (8)–(10)`, `Figures 1 & 2`,
and `Assumption 4.3`) of Ide and Narimatsu (`arXiv:2310.20220v1`):
- quadratic eigenvalues `μ_{±m}` (`CRWPath.rootPlus`, `CRWPath.rootMinus`) and eigenvectors
  `u_{±m} = a_m + μ_{±m} b_m` (`CRWPath.modeEigVecPlus`, `CRWPath.modeEigVecMinus`),
- discriminant condition `CRWPath.SatisfiesDiscBounds` (`Assumption 4.3`),
- sharp open-interval localizations (`Fig. 1` for `ν_2 > 0` and `Fig. 2` for `ν_2 < 0`) and
  pairwise distinctness of all `2n` roots `{μ_{±m} : m < n}` from each other, from `1`, and
  from `ν_2`.

## Main declarations

- `Papers.arxiv_2310_20220.CRWPath.rootPlus`, `CRWPath.rootMinus`: Quadratic eigenvalues
  `μ_{±m}` (`Eq. (9)`).
- `Papers.arxiv_2310_20220.CRWPath.modeEigVecPlus`, `CRWPath.modeEigVecMinus`: Eigenvectors
  `u_{±m}` of `U`.
- `Papers.arxiv_2310_20220.CRWPath.SatisfiesDiscBounds`: Discriminant condition
  (`Assumption 4.3`).
- `Papers.arxiv_2310_20220.CRWPath.nu2_pos_root_intervals`,
  `Papers.arxiv_2310_20220.CRWPath.nu2_neg_posEig_root_intervals`,
  `Papers.arxiv_2310_20220.CRWPath.nu2_neg_negEig_root_intervals`: Exact root intervals
  illustrated in `Figures 1 & 2`.

## Source correspondence

Corresponds to `main.tex` (Section 4.1, lines 274–445):
- `Eqs. (8)–(10)` (lines 274–304):
  `CRWPath.rootPlus`, `CRWPath.rootMinus`, `CRWPath.modeEigVecPlus`, `CRWPath.modeEigVecMinus`.
- `Fig. 1` (lines 307–363): `CRWPath.nu2_pos_root_intervals`.
- `Fig. 2` (lines 366–436): `CRWPath.nu2_neg_posEig_root_intervals`,
  `CRWPath.nu2_neg_negEig_root_intervals`.
- `Assumption 4.3` (lines 439–441): `CRWPath.SatisfiesDiscBounds`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_20220

noncomputable section

namespace CRWPath

variable {n : ℕ} (w : CRWPath n)

/-- Discriminant `(1 - ν_2)^2 λ_m^2 + 4 ν_2` of `Eq. (8)`. -/
def rootDisc (m : Fin (n + 1)) : ℝ :=
  (1 - w.nu2Const) ^ 2 * (w.jacobiEigVal m) ^ 2 + 4 * w.nu2Const

/-- Definitional expansion of `CRWPath.rootDisc`. -/
theorem rootDisc_def (m : Fin (n + 1)) :
    w.rootDisc m = (1 - w.nu2Const) ^ 2 * (w.jacobiEigVal m) ^ 2 + 4 * w.nu2Const := by rfl

/-- Upper quadratic root `μ_{+m}` in `Eq. (9)`. -/
def rootPlus (m : Fin (n + 1)) : ℝ :=
  ((1 - w.nu2Const) * w.jacobiEigVal m + Real.sqrt (w.rootDisc m)) / 2

/-- Definitional expansion of `CRWPath.rootPlus`. -/
theorem rootPlus_def (m : Fin (n + 1)) :
    w.rootPlus m = ((1 - w.nu2Const) * w.jacobiEigVal m + Real.sqrt (w.rootDisc m)) / 2 := by rfl

/-- Lower quadratic root `μ_{-m}` in `Eq. (9)`. -/
def rootMinus (m : Fin (n + 1)) : ℝ :=
  ((1 - w.nu2Const) * w.jacobiEigVal m - Real.sqrt (w.rootDisc m)) / 2

/-- Definitional expansion of `CRWPath.rootMinus`. -/
theorem rootMinus_def (m : Fin (n + 1)) :
    w.rootMinus m = ((1 - w.nu2Const) * w.jacobiEigVal m - Real.sqrt (w.rootDisc m)) / 2 := by rfl

/-- Eigenvector `u_{+m} = a_m + μ_{+m} b_m` of `U` (line 290 of `main.tex`). -/
def modeEigVecPlus (m : Fin (n + 1)) : StateSpace n :=
  w.modeVecA m + w.rootPlus m • w.modeVecB m

/-- Definitional expansion of `CRWPath.modeEigVecPlus`. -/
theorem modeEigVecPlus_def (m : Fin (n + 1)) :
    w.modeEigVecPlus m = w.modeVecA m + w.rootPlus m • w.modeVecB m := by rfl

/-- Eigenvector `u_{-m} = a_m + μ_{-m} b_m` of `U` (line 290 of `main.tex`). -/
def modeEigVecMinus (m : Fin (n + 1)) : StateSpace n :=
  w.modeVecA m + w.rootMinus m • w.modeVecB m

/-- Definitional expansion of `CRWPath.modeEigVecMinus`. -/
theorem modeEigVecMinus_def (m : Fin (n + 1)) :
    w.modeEigVecMinus m = w.modeVecA m + w.rootMinus m • w.modeVecB m := by rfl

/-- **Assumption 4.3 & Regime Hypothesis of Theorem 4.4**:
Either `ν_2 > 0`, or `ν_2 < 0` and every eigenvalue `λ_m` of `B` satisfies
`√(-4 ν_2) / (1 - ν_2) < |λ_m| ≤ 1`. -/
def SatisfiesDiscBounds : Prop :=
  0 < w.nu2Const ∨
    (w.nu2Const < 0 ∧ ∀ m : Fin (n + 1),
      Real.sqrt (-4 * w.nu2Const) / (1 - w.nu2Const) < |w.jacobiEigVal m| ∧
        |w.jacobiEigVal m| ≤ 1)

/-- Definitional characterization of `CRWPath.SatisfiesDiscBounds`. -/
theorem satisfiesDiscBounds_def :
    w.SatisfiesDiscBounds ↔
      0 < w.nu2Const ∨
        (w.nu2Const < 0 ∧ ∀ m : Fin (n + 1),
          Real.sqrt (-4 * w.nu2Const) / (1 - w.nu2Const) < |w.jacobiEigVal m| ∧
            |w.jacobiEigVal m| ≤ 1) := by rfl

theorem rootDisc_pos (hb : w.SatisfiesDiscBounds) (m : Fin (n + 1)) :
    0 < w.rootDisc m := by
  rcases hb with hpos | ⟨hneg, hbound⟩
  · dsimp [rootDisc]
    have h1 : 0 ≤ (1 - w.nu2Const) ^ 2 * (w.jacobiEigVal m) ^ 2 := by positivity
    linarith
  · obtain ⟨hlt, _⟩ := hbound m
    have h1nu : 0 < 1 - w.nu2Const := w.one_sub_nu2Const_pos
    have hmul : Real.sqrt (-4 * w.nu2Const) < (1 - w.nu2Const) * |w.jacobiEigVal m| := by
      have h := (div_lt_iff₀ h1nu).mp hlt
      linarith
    have hsq1 : (Real.sqrt (-4 * w.nu2Const)) ^ 2 = -4 * w.nu2Const :=
      Real.sq_sqrt (by linarith)
    have hnonneg : 0 ≤ (1 - w.nu2Const) * |w.jacobiEigVal m| :=
      mul_nonneg h1nu.le (abs_nonneg _)
    have hsq2 : (Real.sqrt (-4 * w.nu2Const)) ^ 2 <
        ((1 - w.nu2Const) * |w.jacobiEigVal m|) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hnonneg]; exact hmul)
    dsimp [rootDisc]
    have heq : ((1 - w.nu2Const) * |w.jacobiEigVal m|) ^ 2 =
        (1 - w.nu2Const) ^ 2 * (w.jacobiEigVal m) ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith

theorem rootPlus_sq (hb : w.SatisfiesDiscBounds) (m : Fin (n + 1)) :
    (w.rootPlus m) ^ 2 - (1 - w.nu2Const) * w.jacobiEigVal m * w.rootPlus m - w.nu2Const = 0 := by
  have hd := (w.rootDisc_pos hb m).le
  dsimp [rootPlus]
  have hsq : (Real.sqrt (w.rootDisc m)) ^ 2 = w.rootDisc m := Real.sq_sqrt hd
  calc (((1 - w.nu2Const) * w.jacobiEigVal m + Real.sqrt (w.rootDisc m)) / 2) ^ 2 -
        (1 - w.nu2Const) * w.jacobiEigVal m *
          (((1 - w.nu2Const) * w.jacobiEigVal m + Real.sqrt (w.rootDisc m)) / 2) - w.nu2Const
      = ((Real.sqrt (w.rootDisc m)) ^ 2 - (1 - w.nu2Const) ^ 2 * (w.jacobiEigVal m) ^ 2 -
          4 * w.nu2Const) / 4 := by ring
    _ = 0 := by rw [hsq]; dsimp [rootDisc]; ring

theorem rootMinus_sq (hb : w.SatisfiesDiscBounds) (m : Fin (n + 1)) :
    (w.rootMinus m) ^ 2 - (1 - w.nu2Const) * w.jacobiEigVal m * w.rootMinus m - w.nu2Const = 0 := by
  have hd := (w.rootDisc_pos hb m).le
  dsimp [rootMinus]
  have hsq : (Real.sqrt (w.rootDisc m)) ^ 2 = w.rootDisc m := Real.sq_sqrt hd
  calc (((1 - w.nu2Const) * w.jacobiEigVal m - Real.sqrt (w.rootDisc m)) / 2) ^ 2 -
        (1 - w.nu2Const) * w.jacobiEigVal m *
          (((1 - w.nu2Const) * w.jacobiEigVal m - Real.sqrt (w.rootDisc m)) / 2) - w.nu2Const
      = ((Real.sqrt (w.rootDisc m)) ^ 2 - (1 - w.nu2Const) ^ 2 * (w.jacobiEigVal m) ^ 2 -
          4 * w.nu2Const) / 4 := by ring
    _ = 0 := by rw [hsq]; dsimp [rootDisc]; ring

/-- Vieta sum relation `μ_{-m} + μ_{+m} = (1 - ν_2) λ_m` (`Eq. (10)`). -/
theorem rootMinus_add_rootPlus (m : Fin (n + 1)) :
    w.rootMinus m + w.rootPlus m = (1 - w.nu2Const) * w.jacobiEigVal m := by
  dsimp [rootMinus, rootPlus]; ring

/-- Vieta product relation `μ_{-m} μ_{+m} = -ν_2` (`Eq. (10)`). -/
theorem rootMinus_mul_rootPlus (hb : w.SatisfiesDiscBounds) (m : Fin (n + 1)) :
    w.rootMinus m * w.rootPlus m = -w.nu2Const := by
  have hd := (w.rootDisc_pos hb m).le
  dsimp [rootMinus, rootPlus]
  have hsq : (Real.sqrt (w.rootDisc m)) ^ 2 = w.rootDisc m := Real.sq_sqrt hd
  calc (((1 - w.nu2Const) * w.jacobiEigVal m - Real.sqrt (w.rootDisc m)) / 2) *
        (((1 - w.nu2Const) * w.jacobiEigVal m + Real.sqrt (w.rootDisc m)) / 2)
      = ((1 - w.nu2Const) ^ 2 * (w.jacobiEigVal m) ^ 2 - (Real.sqrt (w.rootDisc m)) ^ 2) / 4 := by
        ring
    _ = -w.nu2Const := by rw [hsq]; dsimp [rootDisc]; ring

theorem rootMinus_lt_rootPlus (hb : w.SatisfiesDiscBounds) (m : Fin (n + 1)) :
    w.rootMinus m < w.rootPlus m := by
  have hsq : 0 < Real.sqrt (w.rootDisc m) := Real.sqrt_pos.mpr (w.rootDisc_pos hb m)
  dsimp [rootMinus, rootPlus]
  linarith

/-- `U u_{+m} = μ_{+m} u_{+m}` under `Assumption 4.1` and `SatisfiesDiscBounds`. -/
theorem evolOp_mulVec_modeEigVecPlus {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) (m : Fin (n + 1)) :
    w.evolOp *ᵥ w.modeEigVecPlus m = w.rootPlus m • w.modeEigVecPlus m := by
  dsimp [modeEigVecPlus]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, evolOp_mulVec_modeVecA hiso,
    evolOp_mulVec_modeVecB hiso]
  have hq := w.rootPlus_sq hb m
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc w.nu2Const * w.modeVecB m s +
        w.rootPlus m * (w.modeVecA m s + (1 - w.nu2Const) * w.jacobiEigVal m * w.modeVecB m s)
      = w.rootPlus m * (w.modeVecA m s + w.rootPlus m * w.modeVecB m s) -
          w.modeVecB m s * ((w.rootPlus m) ^ 2 -
            (1 - w.nu2Const) * w.jacobiEigVal m * w.rootPlus m - w.nu2Const) := by ring
    _ = w.rootPlus m * (w.modeVecA m s + w.rootPlus m * w.modeVecB m s) := by
        rw [hq, mul_zero, sub_zero]

/-- `U u_{-m} = μ_{-m} u_{-m}` under `Assumption 4.1` and `SatisfiesDiscBounds`. -/
theorem evolOp_mulVec_modeEigVecMinus {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) (m : Fin (n + 1)) :
    w.evolOp *ᵥ w.modeEigVecMinus m = w.rootMinus m • w.modeEigVecMinus m := by
  dsimp [modeEigVecMinus]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, evolOp_mulVec_modeVecA hiso,
    evolOp_mulVec_modeVecB hiso]
  have hq := w.rootMinus_sq hb m
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc w.nu2Const * w.modeVecB m s +
        w.rootMinus m * (w.modeVecA m s + (1 - w.nu2Const) * w.jacobiEigVal m * w.modeVecB m s)
      = w.rootMinus m * (w.modeVecA m s + w.rootMinus m * w.modeVecB m s) -
          w.modeVecB m s * ((w.rootMinus m) ^ 2 -
            (1 - w.nu2Const) * w.jacobiEigVal m * w.rootMinus m - w.nu2Const) := by ring
    _ = w.rootMinus m * (w.modeVecA m s + w.rootMinus m * w.modeVecB m s) := by
        rw [hq, mul_zero, sub_zero]

private lemma root_poly_neg_one_pos {w : CRWPath n} (hb : w.SatisfiesDiscBounds)
    {m : Fin (n + 1)} (hm : m.1 < n) :
    0 < (w.rootMinus m + 1) * (w.rootPlus m + 1) := by
  have h1nu : 0 < 1 - w.nu2Const := w.one_sub_nu2Const_pos
  have hlam_gt : -1 < w.jacobiEigVal m := w.neg_one_lt_jacobiEigVal_of_lt_last hm
  calc (w.rootMinus m + 1) * (w.rootPlus m + 1)
      = w.rootMinus m * w.rootPlus m + (w.rootMinus m + w.rootPlus m) + 1 := by ring
    _ = -w.nu2Const + (1 - w.nu2Const) * w.jacobiEigVal m + 1 := by
        rw [w.rootMinus_mul_rootPlus hb m, w.rootMinus_add_rootPlus m]
    _ = (1 - w.nu2Const) * (w.jacobiEigVal m + 1) := by ring
    _ > 0 := mul_pos h1nu (by linarith)

private lemma root_poly_pos_one_pos {w : CRWPath n} (hb : w.SatisfiesDiscBounds)
    (m : Fin (n + 1)) :
    0 < (1 - w.rootMinus m) * (1 - w.rootPlus m) := by
  have h1nu : 0 < 1 - w.nu2Const := w.one_sub_nu2Const_pos
  have hlam_lt : w.jacobiEigVal m < 1 := w.jacobiEigVal_lt_one m
  calc (1 - w.rootMinus m) * (1 - w.rootPlus m)
      = 1 - (w.rootMinus m + w.rootPlus m) + w.rootMinus m * w.rootPlus m := by ring
    _ = 1 - (1 - w.nu2Const) * w.jacobiEigVal m + (-w.nu2Const) := by
        rw [w.rootMinus_add_rootPlus m, w.rootMinus_mul_rootPlus hb m]
    _ = (1 - w.nu2Const) * (1 - w.jacobiEigVal m) := by ring
    _ > 0 := mul_pos h1nu (by linarith)

/-- **Figure 1**: When `ν_2 > 0` and `-1 < λ_m < 1`, we have
`μ_{-m} ∈ (-1, -ν_2)` and `μ_{+m} ∈ (ν_2, 1)`. -/
theorem nu2_pos_root_intervals (hpos : 0 < w.nu2Const) {m : Fin (n + 1)} (hm : m.1 < n) :
    (-1 < w.rootMinus m ∧ w.rootMinus m < -w.nu2Const) ∧
      (w.nu2Const < w.rootPlus m ∧ w.rootPlus m < 1) := by
  have hb : w.SatisfiesDiscBounds := Or.inl hpos
  have hprod : w.rootMinus m * w.rootPlus m = -w.nu2Const := w.rootMinus_mul_rootPlus hb m
  have hlt : w.rootMinus m < w.rootPlus m := w.rootMinus_lt_rootPlus hb m
  have hm_neg : w.rootMinus m < 0 := by nlinarith
  have hp_pos : 0 < w.rootPlus m := by nlinarith
  have hpoly_neg1 := root_poly_neg_one_pos hb hm
  have hpoly_pos1 := root_poly_pos_one_pos hb m
  have hm_gt_neg1 : -1 < w.rootMinus m := by nlinarith
  have hp_lt_1 : w.rootPlus m < 1 := by nlinarith
  have hm_lt_nnu : w.rootMinus m < -w.nu2Const := by nlinarith
  have hp_gt_nu : w.nu2Const < w.rootPlus m := by nlinarith
  exact ⟨⟨hm_gt_neg1, hm_lt_nnu⟩, ⟨hp_gt_nu, hp_lt_1⟩⟩

/-- **Figure 2 (positive-`λ_m` branch)**: When `ν_2 < 0`, `SatisfiesDiscBounds`,
and `0 < λ_m < 1`, we have `μ_{-m} ∈ (-ν_2, √(-ν_2))` and `μ_{+m} ∈ (√(-ν_2), 1)`. -/
theorem nu2_neg_posEig_root_intervals (hb : w.SatisfiesDiscBounds) (hneg : w.nu2Const < 0)
    {m : Fin (n + 1)} (hm : m.1 < n) (hlam_pos : 0 < w.jacobiEigVal m) :
    (-w.nu2Const < w.rootMinus m ∧ w.rootMinus m < Real.sqrt (-w.nu2Const)) ∧
      (Real.sqrt (-w.nu2Const) < w.rootPlus m ∧ w.rootPlus m < 1) := by
  have _ := hm
  have h1nu : 0 < 1 - w.nu2Const := w.one_sub_nu2Const_pos
  have hsum : w.rootMinus m + w.rootPlus m = (1 - w.nu2Const) * w.jacobiEigVal m :=
    w.rootMinus_add_rootPlus m
  have hprod : w.rootMinus m * w.rootPlus m = -w.nu2Const := w.rootMinus_mul_rootPlus hb m
  have hlt : w.rootMinus m < w.rootPlus m := w.rootMinus_lt_rootPlus hb m
  have hs_sq : (Real.sqrt (-w.nu2Const)) ^ 2 = -w.nu2Const := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < Real.sqrt (-w.nu2Const) := Real.sqrt_pos.mpr (by linarith)
  have hsum_pos : 0 < w.rootMinus m + w.rootPlus m := by rw [hsum]; exact mul_pos h1nu hlam_pos
  have hprod_pos : 0 < w.rootMinus m * w.rootPlus m := by rw [hprod]; linarith
  have hm_pos : 0 < w.rootMinus m := by nlinarith
  have hp_pos : 0 < w.rootPlus m := by nlinarith
  have hpoly_pos1 := root_poly_pos_one_pos hb m
  have hnu_gt : -1 < w.nu2Const := w.neg_one_lt_nu2Const
  have hp_lt_1 : w.rootPlus m < 1 := by nlinarith
  have hm_gt_nnu : -w.nu2Const < w.rootMinus m := by nlinarith
  have hdiff_s : (w.rootPlus m - Real.sqrt (-w.nu2Const)) *
      (w.rootMinus m - Real.sqrt (-w.nu2Const)) < 0 := by
    have hdisj : Real.sqrt (-w.nu2Const) * (w.rootMinus m + w.rootPlus m) >
        2 * (-w.nu2Const) := by
      rcases hb with hpos | ⟨_, hbound⟩
      · linarith
      · obtain ⟨hb1, _⟩ := hbound m
        rw [abs_of_pos hlam_pos] at hb1
        have hmul : Real.sqrt (-4 * w.nu2Const) < (1 - w.nu2Const) * w.jacobiEigVal m := by
          have h := (div_lt_iff₀ h1nu).mp hb1
          linarith
        have h4 : Real.sqrt (-4 * w.nu2Const) = 2 * Real.sqrt (-w.nu2Const) := by
          have : -4 * w.nu2Const = 4 * (-w.nu2Const) := by ring
          rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        nlinarith [hs_sq]
    nlinarith [hs_sq]
  have hm_lt_s : w.rootMinus m < Real.sqrt (-w.nu2Const) := by nlinarith
  have hp_gt_s : Real.sqrt (-w.nu2Const) < w.rootPlus m := by nlinarith
  exact ⟨⟨hm_gt_nnu, hm_lt_s⟩, ⟨hp_gt_s, hp_lt_1⟩⟩

/-- **Figure 2 (negative-`λ_m` branch)**: When `ν_2 < 0`, `SatisfiesDiscBounds`,
and `-1 < λ_m < 0`, we have `μ_{-m} ∈ (-1, -√(-ν_2))` and `μ_{+m} ∈ (-√(-ν_2), ν_2)`. -/
theorem nu2_neg_negEig_root_intervals (hb : w.SatisfiesDiscBounds) (hneg : w.nu2Const < 0)
    {m : Fin (n + 1)} (hm : m.1 < n) (hlam_neg : w.jacobiEigVal m < 0) :
    (-1 < w.rootMinus m ∧ w.rootMinus m < -Real.sqrt (-w.nu2Const)) ∧
      (-Real.sqrt (-w.nu2Const) < w.rootPlus m ∧ w.rootPlus m < w.nu2Const) := by
  have h1nu : 0 < 1 - w.nu2Const := w.one_sub_nu2Const_pos
  have hsum : w.rootMinus m + w.rootPlus m = (1 - w.nu2Const) * w.jacobiEigVal m :=
    w.rootMinus_add_rootPlus m
  have hprod : w.rootMinus m * w.rootPlus m = -w.nu2Const := w.rootMinus_mul_rootPlus hb m
  have hlt : w.rootMinus m < w.rootPlus m := w.rootMinus_lt_rootPlus hb m
  have hs_sq : (Real.sqrt (-w.nu2Const)) ^ 2 = -w.nu2Const := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < Real.sqrt (-w.nu2Const) := Real.sqrt_pos.mpr (by linarith)
  have hsum_neg : w.rootMinus m + w.rootPlus m < 0 := by
    rw [hsum]; exact mul_neg_of_pos_of_neg h1nu hlam_neg
  have hprod_pos : 0 < w.rootMinus m * w.rootPlus m := by rw [hprod]; linarith
  have hm_neg : w.rootMinus m < 0 := by nlinarith
  have hp_neg : w.rootPlus m < 0 := by nlinarith
  have hpoly_neg1 := root_poly_neg_one_pos hb hm
  have hnu_gt : -1 < w.nu2Const := w.neg_one_lt_nu2Const
  have hm_gt_neg1 : -1 < w.rootMinus m := by nlinarith
  have hp_lt_nu : w.rootPlus m < w.nu2Const := by nlinarith
  have hdiff_s : (w.rootPlus m + Real.sqrt (-w.nu2Const)) *
      (w.rootMinus m + Real.sqrt (-w.nu2Const)) < 0 := by
    have hdisj : Real.sqrt (-w.nu2Const) * (-(w.rootMinus m + w.rootPlus m)) >
        2 * (-w.nu2Const) := by
      rcases hb with hpos | ⟨_, hbound⟩
      · linarith
      · obtain ⟨hb1, _⟩ := hbound m
        rw [abs_of_neg hlam_neg] at hb1
        have hmul : Real.sqrt (-4 * w.nu2Const) < (1 - w.nu2Const) * (-w.jacobiEigVal m) := by
          have h := (div_lt_iff₀ h1nu).mp hb1
          linarith
        have h4 : Real.sqrt (-4 * w.nu2Const) = 2 * Real.sqrt (-w.nu2Const) := by
          have : -4 * w.nu2Const = 4 * (-w.nu2Const) := by ring
          rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        nlinarith [hs_sq]
    nlinarith [hs_sq]
  have hm_lt_ns : w.rootMinus m < -Real.sqrt (-w.nu2Const) := by nlinarith
  have hp_gt_ns : -Real.sqrt (-w.nu2Const) < w.rootPlus m := by nlinarith
  exact ⟨⟨hm_gt_neg1, hm_lt_ns⟩, ⟨hp_gt_ns, hp_lt_nu⟩⟩

/-- For every `m < n`, `|μ_{+m}| < 1`. -/
theorem abs_rootPlus_lt_one (hb : w.SatisfiesDiscBounds) {m : Fin (n + 1)} (hm : m.1 < n) :
    |w.rootPlus m| < 1 := by
  rcases hb with hpos | ⟨hneg, hbound⟩
  · obtain ⟨_, hp1, hp2⟩ := w.nu2_pos_root_intervals hpos hm
    rw [abs_lt]; constructor <;> linarith [w.neg_one_lt_nu2Const]
  · have hne0 : w.jacobiEigVal m ≠ 0 := by
      intro h0; obtain ⟨hlt, _⟩ := hbound m; rw [h0, abs_zero] at hlt
      exact absurd hlt (not_lt_of_ge (div_nonneg (Real.sqrt_nonneg _) w.one_sub_nu2Const_pos.le))
    rcases lt_trichotomy (w.jacobiEigVal m) 0 with hlam_neg | h0 | hlam_pos
    · obtain ⟨_, hp1, hp2⟩ :=
        w.nu2_neg_negEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm hlam_neg
      have hs_lt1 : Real.sqrt (-w.nu2Const) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith [w.neg_one_lt_nu2Const]
      rw [abs_lt]; constructor <;> linarith
    · exact absurd h0 hne0
    · obtain ⟨_, hp1, hp2⟩ :=
        w.nu2_neg_posEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm hlam_pos
      have hs_pos : 0 < Real.sqrt (-w.nu2Const) := Real.sqrt_pos.mpr (by linarith)
      rw [abs_lt]; constructor <;> linarith

/-- For every `m < n`, `|μ_{-m}| < 1`. -/
theorem abs_rootMinus_lt_one (hb : w.SatisfiesDiscBounds) {m : Fin (n + 1)} (hm : m.1 < n) :
    |w.rootMinus m| < 1 := by
  rcases hb with hpos | ⟨hneg, hbound⟩
  · obtain ⟨⟨hm1, hm2⟩, _⟩ := w.nu2_pos_root_intervals hpos hm
    rw [abs_lt]; constructor <;> linarith [w.nu2Const_lt_one]
  · have hne0 : w.jacobiEigVal m ≠ 0 := by
      intro h0; obtain ⟨hlt, _⟩ := hbound m; rw [h0, abs_zero] at hlt
      exact absurd hlt (not_lt_of_ge (div_nonneg (Real.sqrt_nonneg _) w.one_sub_nu2Const_pos.le))
    rcases lt_trichotomy (w.jacobiEigVal m) 0 with hlam_neg | h0 | hlam_pos
    · obtain ⟨⟨hm1, hm2⟩, _⟩ :=
        w.nu2_neg_negEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm hlam_neg
      have hs_pos : 0 < Real.sqrt (-w.nu2Const) := Real.sqrt_pos.mpr (by linarith)
      rw [abs_lt]; constructor <;> linarith
    · exact absurd h0 hne0
    · obtain ⟨⟨hm1, hm2⟩, _⟩ :=
        w.nu2_neg_posEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm hlam_pos
      have hs_lt1 : Real.sqrt (-w.nu2Const) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith [w.neg_one_lt_nu2Const]
      rw [abs_lt]; constructor <;> linarith [w.nu2Const_lt_one]

theorem rootPlus_ne_nu2Const (hb : w.SatisfiesDiscBounds) {m : Fin (n + 1)} (hm : m.1 < n) :
    w.rootPlus m ≠ w.nu2Const := by
  intro heq
  have hq := w.rootPlus_sq hb m
  rw [heq] at hq
  have h1nu : 1 - w.nu2Const ≠ 0 := w.one_sub_nu2Const_ne_zero
  have hnu : w.nu2Const ≠ 0 := w.nu2Const_ne_zero
  have hlam : w.jacobiEigVal m = -1 := by
    have : w.nu2Const * (1 - w.nu2Const) * (w.jacobiEigVal m + 1) = 0 := by linear_combination -hq
    rcases mul_eq_zero.mp this with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact absurd h1a hnu
      · exact absurd h1b h1nu
    · exact add_eq_zero_iff_eq_neg.mp h2
  linarith [w.neg_one_lt_jacobiEigVal_of_lt_last hm]

theorem rootMinus_ne_nu2Const (hb : w.SatisfiesDiscBounds) {m : Fin (n + 1)} (hm : m.1 < n) :
    w.rootMinus m ≠ w.nu2Const := by
  intro heq
  have hq := w.rootMinus_sq hb m
  rw [heq] at hq
  have h1nu : 1 - w.nu2Const ≠ 0 := w.one_sub_nu2Const_ne_zero
  have hnu : w.nu2Const ≠ 0 := w.nu2Const_ne_zero
  have hlam : w.jacobiEigVal m = -1 := by
    have : w.nu2Const * (1 - w.nu2Const) * (w.jacobiEigVal m + 1) = 0 := by linear_combination -hq
    rcases mul_eq_zero.mp this with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact absurd h1a hnu
      · exact absurd h1b h1nu
    · exact add_eq_zero_iff_eq_neg.mp h2
  linarith [w.neg_one_lt_jacobiEigVal_of_lt_last hm]

/-- Simplicity of `μ_{+m}` with respect to `m`: distinct `m` produce distinct `μ_{+m}`. -/
theorem rootPlus_injective (hb : w.SatisfiesDiscBounds) :
    Function.Injective w.rootPlus := by
  intro m₁ m₂ heq
  have hq1 := w.rootPlus_sq hb m₁
  have hq2 := w.rootPlus_sq hb m₂
  rw [heq] at hq1
  have hp_ne : w.rootPlus m₂ ≠ 0 := by
    intro h0; rw [h0] at hq2; exact w.nu2Const_ne_zero (by linarith)
  have h1nu : 1 - w.nu2Const ≠ 0 := w.one_sub_nu2Const_ne_zero
  have hlam_eq : w.jacobiEigVal m₁ = w.jacobiEigVal m₂ := by
    have hdiff : (1 - w.nu2Const) * w.rootPlus m₂ *
        (w.jacobiEigVal m₁ - w.jacobiEigVal m₂) = 0 := by
      linear_combination hq2 - hq1
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact absurd h1a h1nu
      · exact absurd h1b hp_ne
    · exact sub_eq_zero.mp h2
  exact w.jacobiEigVal_injective hlam_eq

/-- Simplicity of `μ_{-m}` with respect to `m`: distinct `m` produce distinct `μ_{-m}`. -/
theorem rootMinus_injective (hb : w.SatisfiesDiscBounds) :
    Function.Injective w.rootMinus := by
  intro m₁ m₂ heq
  have hq1 := w.rootMinus_sq hb m₁
  have hq2 := w.rootMinus_sq hb m₂
  rw [heq] at hq1
  have hm_ne : w.rootMinus m₂ ≠ 0 := by
    intro h0; rw [h0] at hq2; exact w.nu2Const_ne_zero (by linarith)
  have h1nu : 1 - w.nu2Const ≠ 0 := w.one_sub_nu2Const_ne_zero
  have hlam_eq : w.jacobiEigVal m₁ = w.jacobiEigVal m₂ := by
    have hdiff : (1 - w.nu2Const) * w.rootMinus m₂ *
        (w.jacobiEigVal m₁ - w.jacobiEigVal m₂) = 0 := by
      linear_combination hq2 - hq1
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact absurd h1a h1nu
      · exact absurd h1b hm_ne
    · exact sub_eq_zero.mp h2
  exact w.jacobiEigVal_injective hlam_eq

/-- No `μ_{+m₁}` equals any `μ_{-m₂}` for `m₁, m₂ < n`. -/
theorem rootPlus_ne_rootMinus (hb : w.SatisfiesDiscBounds)
    {m₁ m₂ : Fin (n + 1)} (hm₁ : m₁.1 < n) (hm₂ : m₂.1 < n) :
    w.rootPlus m₁ ≠ w.rootMinus m₂ := by
  rcases hb with hpos | ⟨hneg, hbound⟩
  · obtain ⟨_, hp1, _⟩ := w.nu2_pos_root_intervals hpos hm₁
    obtain ⟨⟨_, hm2⟩, _⟩ := w.nu2_pos_root_intervals hpos hm₂
    linarith
  · have h1 : w.jacobiEigVal m₁ ≠ 0 := by
      intro h0; obtain ⟨hlt, _⟩ := hbound m₁; rw [h0, abs_zero] at hlt
      exact absurd hlt (not_lt_of_ge (div_nonneg (Real.sqrt_nonneg _) w.one_sub_nu2Const_pos.le))
    have h2 : w.jacobiEigVal m₂ ≠ 0 := by
      intro h0; obtain ⟨hlt, _⟩ := hbound m₂; rw [h0, abs_zero] at hlt
      exact absurd hlt (not_lt_of_ge (div_nonneg (Real.sqrt_nonneg _) w.one_sub_nu2Const_pos.le))
    rcases lt_trichotomy (w.jacobiEigVal m₁) 0 with h1n | h1z | h1p
    · obtain ⟨_, _, hp2⟩ :=
        w.nu2_neg_negEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm₁ h1n
      rcases lt_trichotomy (w.jacobiEigVal m₂) 0 with h2n | h2z | h2p
      · obtain ⟨⟨_, hm2⟩, _⟩ :=
          w.nu2_neg_negEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm₂ h2n
        have hs_pos : 0 < Real.sqrt (-w.nu2Const) := Real.sqrt_pos.mpr (by linarith)
        linarith
      · exact absurd h2z h2
      · obtain ⟨⟨hm1, _⟩, _⟩ :=
          w.nu2_neg_posEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm₂ h2p
        linarith
    · exact absurd h1z h1
    · obtain ⟨_, hp1, _⟩ :=
        w.nu2_neg_posEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm₁ h1p
      rcases lt_trichotomy (w.jacobiEigVal m₂) 0 with h2n | h2z | h2p
      · obtain ⟨⟨_, hm2⟩, _⟩ :=
          w.nu2_neg_negEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm₂ h2n
        have hs_pos : 0 < Real.sqrt (-w.nu2Const) := Real.sqrt_pos.mpr (by linarith)
        linarith
      · exact absurd h2z h2
      · obtain ⟨⟨_, hm2⟩, _⟩ :=
          w.nu2_neg_posEig_root_intervals (Or.inr ⟨hneg, hbound⟩) hneg hm₂ h2p
        linarith

end CRWPath

end

end Papers.arxiv_2310_20220
