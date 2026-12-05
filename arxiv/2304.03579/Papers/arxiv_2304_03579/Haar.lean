module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Kazemian, Markus Helfert, "A
   lightweight Encryption Method For Privacy-Preserving in Process Mining", arXiv:2304.03579,
   https://arxiv.org/abs/2304.03579, DOI:
   https://doi.org/10.1109/DASC/PiCom/CBDCom/Cy59711.2023.10361442. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar Functions and Discrete Haar Transform Matrices

This module formalizes Definition 1 (Equations (1)–(6)) of Kazemian and Helfert (`arXiv:2304.03579`,
`main.tex:106-144`), together with the orthogonality relation `H⁻¹ = Hᵀ` (`main.tex:234`) and the
top-row `+1` structural property (`main.tex:402`).

## Main definitions

* `Papers.arxiv_2304_03579.haarOrderDecomp`: the dyadic index decomposition `v = 2 ^ a + b - 1`
  of Equation (1) (`main.tex:110`).
* `Papers.arxiv_2304_03579.haarFunction`: the normalized Haar functions `ħ_v(φ)` on `[0, 1]` from
  Equations (2)–(3) (`main.tex:114-121`).
* `Papers.arxiv_2304_03579.unnormHaarMatrix`: the un-normalized Haar matrix `H_{2^l}` defined by
  the Kronecker recursion of Equations (5)–(6) (`main.tex:129-144`).
* `Papers.arxiv_2304_03579.scaledHaarMatrix`: the `√(2^l)`-scaled Haar matrix matching
  Equations (7)–(8) and Tables 1–2 (`main.tex:217-249`, `main.tex:250-302`).
* `Papers.arxiv_2304_03579.normHaarMatrix`: the normalized Haar matrix obtained by sampling
  `haarFunction` at `φ = e / 2 ^ l` (Equations (2)–(4), `main.tex:114-126`).

## Main results

* `Papers.arxiv_2304_03579.haarOrderDecomp_unique`: uniqueness of `v = 2 ^ a + b - 1` for
  `1 ≤ v < 2 ^ l` with `a < l` and `1 ≤ b ≤ 2 ^ a`, plus the counterexample
  `haarOrderDecomp_nonunique_of_zero_le` when `0 ≤ b` is permitted (`main.tex:112`).
* `Papers.arxiv_2304_03579.unnormHaarMatrix_eq_tauCeti_haarFun`: entrywise agreement between the
  Kronecker-recursive `unnormHaarMatrix` and `TauCeti.unitInterval.haarFun` sampled at `e / 2 ^ l`.
* `Papers.arxiv_2304_03579.normHaarMatrix_eq_smul_scaledHaarMatrix`:
  `normHaarMatrix l = (√(2 ^ l))⁻¹ • scaledHaarMatrix l`.
* `Papers.arxiv_2304_03579.normHaarMatrix_mul_transpose` and
  `Papers.arxiv_2304_03579.normHaarMatrix_transpose_mul`: orthogonality `H * Hᵀ = 1` and
  `Hᵀ * H = 1` (`main.tex:234`).
* `Papers.arxiv_2304_03579.unnormHaarMatrix_not_orthogonal_two`: counterexample showing the
  un-normalized Equation (5) matrix at `l = 2` does not satisfy `H * Hᵀ = 1` or
  `H * Hᵀ = 4 • 1`.
* `Papers.arxiv_2304_03579.unnormHaarMatrix_top_row` and
  `Papers.arxiv_2304_03579.scaledHaarMatrix_top_row`: the top row consists solely of `+1`
  (`main.tex:402`).
-/

public section

namespace Papers.arxiv_2304_03579

open Matrix TauCeti.unitInterval
open scoped Kronecker unitInterval

/-! ### Dyadic order decomposition (Equation (1)) -/

/-- Dyadic order decomposition `(a, b)` for a positive Haar function index `v ≥ 1`, satisfying
`v = 2 ^ a + b - 1` with `1 ≤ b ≤ 2 ^ a`. For `v = 0` it returns `(0, 0)` corresponding to
`ħ_{00}` (`main.tex:110-114`). -/
def haarOrderDecomp (v : ℕ) : ℕ × ℕ :=
  if v = 0 then (0, 0) else (Nat.log 2 v, v - 2 ^ Nat.log 2 v + 1)

/-- For `v = 0`, `haarOrderDecomp 0 = (0, 0)`. -/
@[simp]
theorem haarOrderDecomp_zero : haarOrderDecomp 0 = (0, 0) := by
  simp [haarOrderDecomp]

/-- For `v ≠ 0`, `haarOrderDecomp v = (Nat.log 2 v, v - 2 ^ Nat.log 2 v + 1)`. -/
theorem haarOrderDecomp_of_ne_zero {v : ℕ} (hv : v ≠ 0) :
    haarOrderDecomp v = (Nat.log 2 v, v - 2 ^ Nat.log 2 v + 1) := by
  simp [haarOrderDecomp, hv]

/-- **Uniqueness of the Haar order decomposition** (repaired Equation (1), `main.tex:110-112`):
every `v` with `1 ≤ v < 2 ^ l` admits a unique pair `(a, b)` with `a < l`, `1 ≤ b ≤ 2 ^ a`, and
`v = 2 ^ a + b - 1`. -/
theorem haarOrderDecomp_unique {l v : ℕ} (hv1 : 1 ≤ v) (hvl : v < 2 ^ l) :
    ∃! p : ℕ × ℕ, p.1 < l ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 ^ p.1 ∧ v = 2 ^ p.1 + p.2 - 1 := by
  refine ⟨haarOrderDecomp v, ?_, ?_⟩
  · have hv0 : v ≠ 0 := by omega
    rw [haarOrderDecomp_of_ne_zero hv0]
    dsimp only
    have hpow_le : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv0
    have hlt_pow : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self one_lt_two v
    have hlog_lt : Nat.log 2 v < l := by
      by_contra hge
      push Not at hge
      have hle : 2 ^ l ≤ 2 ^ Nat.log 2 v := Nat.pow_le_pow_right two_pos hge
      omega
    rw [pow_succ] at hlt_pow
    refine ⟨hlog_lt, by omega, by omega, by omega⟩
  · rintro ⟨a, b⟩ ⟨_, hb1, hb2, hv_eq⟩
    dsimp only at hb1 hb2 hv_eq
    have hv0 : v ≠ 0 := by omega
    have : 0 < 2 ^ a := Nat.two_pow_pos a
    have hge : 2 ^ a ≤ v := by omega
    have hlt : v < 2 ^ (a + 1) := by rw [pow_succ]; omega
    have ha : Nat.log 2 v = a := Nat.log_eq_of_pow_le_of_lt_pow hge hlt
    rw [haarOrderDecomp_of_ne_zero hv0, ha]
    exact Prod.ext rfl (by dsimp only; omega)

/-- **Counterexample to uniqueness under `0 ≤ b ≤ 2 ^ a`** (`main.tex:112`):
for any `l ≥ 2`, both `(a = 0, b = 1)` and `(a = 1, b = 0)` satisfy `0 ≤ a ≤ l - 1`,
`0 ≤ b ≤ 2 ^ a`, and `2 ^ a + b - 1 = 1`. -/
theorem haarOrderDecomp_nonunique_of_zero_le {l : ℕ} (hl : 2 ≤ l) :
    ∃ p₁ p₂ : ℕ × ℕ, p₁ ≠ p₂ ∧
      p₁.1 ≤ l - 1 ∧ p₁.2 ≤ 2 ^ p₁.1 ∧ 2 ^ p₁.1 + p₁.2 - 1 = 1 ∧
      p₂.1 ≤ l - 1 ∧ p₂.2 ≤ 2 ^ p₂.1 ∧ 2 ^ p₂.1 + p₂.2 - 1 = 1 :=
  ⟨(0, 1), (1, 0), by decide, by omega, by norm_num, by norm_num, by omega, by norm_num,
    by norm_num⟩

/-! ### Normalized Haar functions on `[0, 1]` (Equations (2)–(3)) -/

/-- Normalized Haar function `ħ_v(φ)` of order `N = 2 ^ l` on `[0, 1]`
(Equations (2)–(3), `main.tex:114-121`). For `v = 0` it equals `1 / √(2 ^ l)` on `[0, 1]`; for
`v ≥ 1` with `(a, b) = haarOrderDecomp v`, it takes values `±√(2 ^ a) / √(2 ^ l)` on the left and
right halves of `[(b - 1) / 2 ^ a, b / 2 ^ a)` and `0` elsewhere. -/
noncomputable def haarFunction (l v : ℕ) (φ : ℝ) : ℝ :=
  if φ < 0 ∨ 1 < φ then 0
  else if v = 0 then (Real.sqrt (2 ^ l : ℝ))⁻¹
  else
    let a := (haarOrderDecomp v).1
    let b := (haarOrderDecomp v).2
    let scale := Real.sqrt (2 ^ a : ℝ) / Real.sqrt (2 ^ l : ℝ)
    if ((b : ℝ) - 1) / (2 ^ a : ℝ) ≤ φ ∧ φ < ((b : ℝ) - 1 / 2) / (2 ^ a : ℝ) then scale
    else if ((b : ℝ) - 1 / 2) / (2 ^ a : ℝ) ≤ φ ∧ φ < (b : ℝ) / (2 ^ a : ℝ) then -scale
    else 0

/-- At `v = 0` and `φ ∈ [0, 1]`, `haarFunction l 0 φ = (√(2 ^ l))⁻¹`
(Equation (2), `main.tex:114`). -/
theorem haarFunction_zero {l : ℕ} {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    haarFunction l 0 φ = (Real.sqrt (2 ^ l : ℝ))⁻¹ := by
  simp [haarFunction, not_lt.mpr h0, not_lt.mpr h1]

/-- Grid point `e / 2 ^ l` in the unit interval `I = [0, 1]` for `e < 2 ^ l`. -/
noncomputable def dyadicGridPoint (l : ℕ) (e : Fin (2 ^ l)) : I :=
  ⟨(e.val : ℝ) / (2 ^ l : ℝ),
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast e.isLt.le)⟩

/-- Value of the grid point `dyadicGridPoint l e` as a real number. -/
@[simp]
theorem coe_dyadicGridPoint (l : ℕ) (e : Fin (2 ^ l)) :
    (dyadicGridPoint l e : ℝ) = (e.val : ℝ) / (2 ^ l : ℝ) := by
  rfl

/-- The `2 ^ l`-cell index of the grid point `e / 2 ^ l` is `e`. -/
theorem cellIdx_dyadicGridPoint (l : ℕ) (e : Fin (2 ^ l)) :
    cellIdx (2 ^ l) (dyadicGridPoint l e) = e.val := by
  have h2l : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  by_cases htop : e.val + 1 < 2 ^ l
  · rw [cellIdx_eq_iff_of_succ_lt htop, coe_dyadicGridPoint]
    push_cast
    refine ⟨le_rfl, div_lt_div_of_pos_right (by linarith) h2l⟩
  · have hlast : e.val = 2 ^ l - 1 := by omega
    rw [hlast, cellIdx_eq_sub_one_iff (Nat.two_pow_pos l), coe_dyadicGridPoint, hlast]
    push_cast
    exact le_rfl

/-- For `k ≤ l`, the level-`k` cell index of `e / 2 ^ l` is `e / 2 ^ (l - k)`. -/
theorem cellIdx_dyadicGridPoint_of_le {k l : ℕ} (hkl : k ≤ l) (e : Fin (2 ^ l)) :
    cellIdx (2 ^ k) (dyadicGridPoint l e) = e.val / 2 ^ (l - k) := by
  have hpow : 2 ^ l = 2 ^ k * 2 ^ (l - k) := by rw [← pow_add, Nat.add_sub_cancel' hkl]
  have h1 := cellIdx_mul_div (m := 2 ^ k) (n := 2 ^ (l - k)) (Nat.two_pow_pos _)
    (dyadicGridPoint l e)
  rw [← hpow, cellIdx_dyadicGridPoint] at h1
  exact h1.symm

/-- For `v ≥ 1` with `v < 2 ^ l`, membership of `e / 2 ^ l` in `dyadicCell (2 * v)` equals the
left-half interval condition of Equation (3). -/
private theorem mem_dyadicCell_two_mul_iff_grid {l v : ℕ} (hv1 : 1 ≤ v) (hvl : v < 2 ^ l)
    (e : Fin (2 ^ l)) :
    dyadicGridPoint l e ∈ dyadicCell (2 * v) ↔
      let a := Nat.log 2 v
      let b := v - 2 ^ a + 1
      ((b : ℝ) - 1) / (2 ^ a : ℝ) ≤ (e.val : ℝ) / (2 ^ l : ℝ) ∧
        (e.val : ℝ) / (2 ^ l : ℝ) < ((b : ℝ) - 1 / 2) / (2 ^ a : ℝ) := by
  set a := Nat.log 2 v
  set b := v - 2 ^ a + 1
  have hv0 : v ≠ 0 := by omega
  have hpow_le : 2 ^ a ≤ v := Nat.pow_log_le_self 2 hv0
  have ha1_le : a + 1 ≤ l := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ l ≤ 2 ^ a := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hlog2v : Nat.log 2 (2 * v) = a + 1 := by
    rw [mul_comm 2 v, Nat.log_mul_base one_lt_two hv0]
  have hcell : dyadicGridPoint l e ∈ dyadicCell (2 * v) ↔
      e.val / 2 ^ (l - (a + 1)) = 2 * (v - 2 ^ a) := by
    rw [dyadicCell_eq_preimage_cellIdx (by omega), hlog2v, Set.mem_preimage, Set.mem_singleton_iff,
      cellIdx_dyadicGridPoint_of_le ha1_le]
    have hsub : 2 * v - 2 ^ (a + 1) = 2 * (v - 2 ^ a) := by rw [pow_succ]; omega
    rw [hsub]
  rw [hcell]
  set d := 2 ^ (l - (a + 1))
  have hd_pos : 0 < d := Nat.two_pow_pos _
  have hpow_split : (2 ^ l : ℝ) = (2 ^ a : ℝ) * (2 * (d : ℝ)) := by
    have hnat : 2 ^ l = 2 ^ a * (2 * d) := by
      dsimp [d]
      rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_cancel' ha1_le]
    exact_mod_cast hnat
  have hdiv_iff : e.val / d = 2 * (v - 2 ^ a) ↔
      2 * (v - 2 ^ a) * d ≤ e.val ∧ e.val < (2 * (v - 2 ^ a) + 1) * d := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← h]; exact Nat.div_mul_le_self e.val d
      · have := Nat.lt_div_mul_add (a := e.val) hd_pos
        rw [h] at this
        linarith
    · rintro ⟨h1, h2⟩
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd_pos).mpr h2))
        ((Nat.le_div_iff_mul_le hd_pos).mpr h1)
  rw [hdiv_iff]
  dsimp only
  have hb_cast : ((b : ℝ) - 1) = ((v - 2 ^ a : ℕ) : ℝ) := by
    dsimp [b]; push_cast; ring
  have hb_half : ((b : ℝ) - 1 / 2) = (((2 * (v - 2 ^ a) + 1 : ℕ) : ℝ) / 2) := by
    dsimp [b]; push_cast; ring
  have h2a_pos : (0 : ℝ) < (2 ^ a : ℝ) := by positivity
  have h2l_pos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  rw [hb_cast, hb_half, div_le_div_iff₀ h2a_pos h2l_pos, div_lt_div_iff₀ h2l_pos h2a_pos,
    hpow_split]
  constructor
  · rintro ⟨h1, h2⟩
    have h1R : ((2 * (v - 2 ^ a) * d : ℕ) : ℝ) ≤ (e.val : ℝ) := by exact_mod_cast h1
    have h2R : (e.val : ℝ) < (((2 * (v - 2 ^ a) + 1) * d : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1R h2R
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have h1R : ((2 * (v - 2 ^ a) * d : ℕ) : ℝ) ≤ (e.val : ℝ) := by push_cast; nlinarith
    have h2R : (e.val : ℝ) < (((2 * (v - 2 ^ a) + 1) * d : ℕ) : ℝ) := by push_cast; nlinarith
    exact ⟨by exact_mod_cast h1R, by exact_mod_cast h2R⟩

/-- Base-2 logarithm of `2 * v + 1` for `v ≥ 1`. -/
private theorem log_two_mul_add_one {v : ℕ} (hv : 1 ≤ v) :
    Nat.log 2 (2 * v + 1) = Nat.log 2 v + 1 := by
  have h1 : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 (by omega)
  have h2 : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self one_lt_two v
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · rw [pow_succ]; omega
  · rw [pow_succ]; omega

/-- For `v ≥ 1` with `v < 2 ^ l`, membership of `e / 2 ^ l` in `dyadicCell (2 * v + 1)` equals the
right-half interval condition of Equation (3). -/
private theorem mem_dyadicCell_two_mul_add_one_iff_grid {l v : ℕ} (hv1 : 1 ≤ v) (hvl : v < 2 ^ l)
    (e : Fin (2 ^ l)) :
    dyadicGridPoint l e ∈ dyadicCell (2 * v + 1) ↔
      let a := Nat.log 2 v
      let b := v - 2 ^ a + 1
      ((b : ℝ) - 1 / 2) / (2 ^ a : ℝ) ≤ (e.val : ℝ) / (2 ^ l : ℝ) ∧
        (e.val : ℝ) / (2 ^ l : ℝ) < (b : ℝ) / (2 ^ a : ℝ) := by
  set a := Nat.log 2 v
  set b := v - 2 ^ a + 1
  have hv0 : v ≠ 0 := by omega
  have hpow_le : 2 ^ a ≤ v := Nat.pow_log_le_self 2 hv0
  have ha1_le : a + 1 ≤ l := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ l ≤ 2 ^ a := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hlog2v1 : Nat.log 2 (2 * v + 1) = a + 1 := log_two_mul_add_one hv1
  have hcell : dyadicGridPoint l e ∈ dyadicCell (2 * v + 1) ↔
      e.val / 2 ^ (l - (a + 1)) = 2 * (v - 2 ^ a) + 1 := by
    rw [dyadicCell_eq_preimage_cellIdx (by omega), hlog2v1, Set.mem_preimage, Set.mem_singleton_iff,
      cellIdx_dyadicGridPoint_of_le ha1_le]
    have hsub : 2 * v + 1 - 2 ^ (a + 1) = 2 * (v - 2 ^ a) + 1 := by rw [pow_succ]; omega
    rw [hsub]
  rw [hcell]
  set d := 2 ^ (l - (a + 1))
  have hd_pos : 0 < d := Nat.two_pow_pos _
  have hpow_split : (2 ^ l : ℝ) = (2 ^ a : ℝ) * (2 * (d : ℝ)) := by
    have hnat : 2 ^ l = 2 ^ a * (2 * d) := by
      dsimp [d]
      rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_cancel' ha1_le]
    exact_mod_cast hnat
  have hdiv_iff : e.val / d = 2 * (v - 2 ^ a) + 1 ↔
      (2 * (v - 2 ^ a) + 1) * d ≤ e.val ∧ e.val < (2 * b) * d := by
    have hb2 : 2 * b = 2 * (v - 2 ^ a) + 2 := by dsimp [b]; omega
    rw [hb2]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← h]; exact Nat.div_mul_le_self e.val d
      · have := Nat.lt_div_mul_add (a := e.val) hd_pos
        rw [h] at this
        linarith
    · rintro ⟨h1, h2⟩
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd_pos).mpr h2))
        ((Nat.le_div_iff_mul_le hd_pos).mpr h1)
  rw [hdiv_iff]
  dsimp only
  have hb_half : ((b : ℝ) - 1 / 2) = (((2 * (v - 2 ^ a) + 1 : ℕ) : ℝ) / 2) := by
    dsimp [b]; push_cast; ring
  have h2a_pos : (0 : ℝ) < (2 ^ a : ℝ) := by positivity
  have h2l_pos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hb_eq : (b : ℝ) = ((v - 2 ^ a : ℕ) : ℝ) + 1 := by dsimp [b]; push_cast; rfl
  rw [hb_half, div_le_div_iff₀ h2a_pos h2l_pos, div_lt_div_iff₀ h2l_pos h2a_pos, hpow_split]
  constructor
  · rintro ⟨h1, h2⟩
    have h1R : (((2 * (v - 2 ^ a) + 1) * d : ℕ) : ℝ) ≤ (e.val : ℝ) := by exact_mod_cast h1
    have h2R : (e.val : ℝ) < ((2 * b * d : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1R h2R ⊢
    rw [hb_eq] at h2R
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right h1R h2a_pos.le; linarith
    · have := mul_lt_mul_of_pos_right h2R h2a_pos; linarith
  · rintro ⟨h1, h2⟩
    push_cast at h1 h2
    have h1R : (((2 * (v - 2 ^ a) + 1) * d : ℕ) : ℝ) ≤ (e.val : ℝ) := by
      push_cast; nlinarith
    have h2R : (e.val : ℝ) < ((2 * b * d : ℕ) : ℝ) := by
      push_cast; rw [hb_eq]; nlinarith
    exact ⟨by exact_mod_cast h1R, by exact_mod_cast h2R⟩

/-- **Bridge to `TauCeti.unitInterval.haarFun`**: at every dyadic grid point `e / 2 ^ l`
(`e < 2 ^ l`), the paper's normalized Haar function `haarFunction l v (e / 2 ^ l)` equals
`(if v = 0 then 1 else √(2 ^ Nat.log 2 v)) / √(2 ^ l) * haarFun v (e / 2 ^ l)`. -/
theorem haarFunction_eq_tauCeti_haarFun {l : ℕ} (v e : Fin (2 ^ l)) :
    haarFunction l v.val (dyadicGridPoint l e : ℝ) =
      (if v.val = 0 then 1 else Real.sqrt (2 ^ Nat.log 2 v.val : ℝ)) /
        Real.sqrt (2 ^ l : ℝ) * haarFun v.val (dyadicGridPoint l e) := by
  have hge0 : (0 : ℝ) ≤ (e.val : ℝ) / (2 ^ l : ℝ) := (dyadicGridPoint l e).2.1
  have hle1 : (e.val : ℝ) / (2 ^ l : ℝ) ≤ 1 := (dyadicGridPoint l e).2.2
  rcases eq_or_ne v.val 0 with hv0 | hvne
  · rw [coe_dyadicGridPoint, hv0, haarFunction_zero hge0 hle1, haarFun_zero]
    simp [div_eq_mul_inv]
  · have hv1 : 1 ≤ v.val := Nat.one_le_iff_ne_zero.mpr hvne
    have hmem0 := mem_dyadicCell_two_mul_iff_grid hv1 v.isLt e
    have hmem1 := mem_dyadicCell_two_mul_add_one_iff_grid hv1 v.isLt e
    rw [coe_dyadicGridPoint]
    unfold haarFunction
    simp only [not_lt.mpr hge0, not_lt.mpr hle1, or_self, ↓reduceIte, hvne,
      haarOrderDecomp_of_ne_zero hvne]
    by_cases hL : dyadicGridPoint l e ∈ dyadicCell (2 * v.val)
    · have hL' : (((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) - 1) / (2 ^ Nat.log 2 v.val : ℝ) ≤
          (e.val : ℝ) / (2 ^ l : ℝ) ∧
          (e.val : ℝ) / (2 ^ l : ℝ) <
            (((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) - 1 / 2) / (2 ^ Nat.log 2 v.val : ℝ) :=
        hmem0.mp hL
      simp only [hL', and_self, ↓reduceIte, haarFun_eq_one hv1 hL, mul_one]
    · have hLnot : ¬((((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) - 1) /
          (2 ^ Nat.log 2 v.val : ℝ) ≤ (e.val : ℝ) / (2 ^ l : ℝ) ∧
          (e.val : ℝ) / (2 ^ l : ℝ) <
            (((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) - 1 / 2) / (2 ^ Nat.log 2 v.val : ℝ)) :=
        fun h ↦ hL (hmem0.mpr h)
      simp only [hLnot, ↓reduceIte]
      by_cases hR : dyadicGridPoint l e ∈ dyadicCell (2 * v.val + 1)
      · have hR' : (((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) - 1 / 2) /
            (2 ^ Nat.log 2 v.val : ℝ) ≤ (e.val : ℝ) / (2 ^ l : ℝ) ∧
            (e.val : ℝ) / (2 ^ l : ℝ) <
              ((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) / (2 ^ Nat.log 2 v.val : ℝ) :=
          hmem1.mp hR
        simp only [hR', and_self, ↓reduceIte, haarFun_eq_neg_one hv1 hR, mul_neg_one]
      · have hRnot : ¬((((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) - 1 / 2) /
            (2 ^ Nat.log 2 v.val : ℝ) ≤ (e.val : ℝ) / (2 ^ l : ℝ) ∧
            (e.val : ℝ) / (2 ^ l : ℝ) <
              ((v.val - 2 ^ Nat.log 2 v.val + 1 : ℕ) : ℝ) / (2 ^ Nat.log 2 v.val : ℝ)) :=
          fun h ↦ hR (hmem1.mpr h)
        have hout : dyadicGridPoint l e ∉ dyadicCell v.val := by
          rw [dyadicCell_eq_union hv1]
          exact not_or.mpr ⟨hL, hR⟩
        simp only [hRnot, ↓reduceIte, haarFun_eq_zero hv1 hout, mul_zero]

/-! ### Kronecker index equivalences and the three Haar matrices (Equations (4)–(6)) -/

/-- Canonical binary-digit column equivalence `Fin (2 ^ l) × Fin 2 ≃ Fin (2 ^ (l + 1))`,
sending `(q, r)` to `2 * q + r`. -/
def finPowTwoProdEquiv (l : ℕ) : Fin (2 ^ l) × Fin 2 ≃ Fin (2 ^ (l + 1)) where
  toFun p := ⟨2 * p.1.val + p.2.val, by rw [pow_succ]; omega⟩
  invFun j := (⟨j.val / 2, by rw [pow_succ] at j; omega⟩, ⟨j.val % 2, Nat.mod_lt _ two_pos⟩)
  left_inv p := by
    rcases p with ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    ext <;> dsimp <;> omega
  right_inv j := by
    ext
    dsimp
    omega

/-- Evaluation formula for `finPowTwoProdEquiv l`. -/
@[simp]
theorem finPowTwoProdEquiv_apply (l : ℕ) (p : Fin (2 ^ l) × Fin 2) :
    finPowTwoProdEquiv l p = ⟨2 * p.1.val + p.2.val, by rw [pow_succ]; omega⟩ := by
  simp [finPowTwoProdEquiv]

/-- The `1 × 2` row vector `[1, 1]` used in Equation (5) (`main.tex:131`). -/
def rowOneOne : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- The `1 × 2` row vector `[1, -1]` used in Equation (5) (`main.tex:132`). -/
def rowOneNegOne : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then 1 else -1

/-- Reindexed Kronecker block `A ⊗ [1, 1]` of size `2 ^ l × 2 ^ (l + 1)`. -/
def kronRowOneOne {l : ℕ} (A : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ) :
    Matrix (Fin (2 ^ l)) (Fin (2 ^ (l + 1))) ℝ :=
  Matrix.of fun i j ↦ (A ⊗ₖ rowOneOne) (i, 0) ((finPowTwoProdEquiv l).symm j)

/-- Reindexed Kronecker block `A ⊗ [1, -1]` of size `2 ^ l × 2 ^ (l + 1)`. -/
def kronRowOneNegOne {l : ℕ} (A : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ) :
    Matrix (Fin (2 ^ l)) (Fin (2 ^ (l + 1))) ℝ :=
  Matrix.of fun i j ↦ (A ⊗ₖ rowOneNegOne) (i, 0) ((finPowTwoProdEquiv l).symm j)

/-- Entrywise formula for `kronRowOneOne A`: duplicates each column. -/
@[simp]
theorem kronRowOneOne_apply {l : ℕ} (A : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ)
    (i : Fin (2 ^ l)) (j : Fin (2 ^ (l + 1))) :
    kronRowOneOne A i j = A i ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ := by
  simp [kronRowOneOne, rowOneOne, finPowTwoProdEquiv]

/-- Entrywise formula for `kronRowOneNegOne A`: maps each entry `a` to `[a, -a]`. -/
@[simp]
theorem kronRowOneNegOne_apply {l : ℕ} (A : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ)
    (i : Fin (2 ^ l)) (j : Fin (2 ^ (l + 1))) :
    kronRowOneNegOne A i j =
      A i ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ * (if j.val % 2 = 0 then 1 else -1) := by
  simp [kronRowOneNegOne, rowOneNegOne, finPowTwoProdEquiv]

/-- **Un-normalized Haar matrix** `H_{2^l}` defined by the Kronecker recursion of Equations (5)–(6)
(`main.tex:129-144`): `H_1 = [1]` and
`H_{2^(l+1)} = [ H_{2^l} ⊗ [1, 1] ; I_{2^l} ⊗ [1, -1] ]`. -/
def unnormHaarMatrix : (l : ℕ) → Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | l + 1 =>
    Matrix.of fun i j ↦
      if h : i.val < 2 ^ l then
        kronRowOneOne (unnormHaarMatrix l) ⟨i.val, h⟩ j
      else
        kronRowOneNegOne (1 : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ)
          ⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩ j

/-- **Scaled Haar matrix** `H̃_{2^l} = √(2 ^ l) • H_norm` matching Equations (7)–(8) and Tables 1–2
(`main.tex:217-302`): `H̃_1 = [1]` and
`H̃_{2^(l+1)} = [ H̃_{2^l} ⊗ [1, 1] ; √(2 ^ l) • I_{2^l} ⊗ [1, -1] ]`. -/
noncomputable def scaledHaarMatrix : (l : ℕ) → Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | l + 1 =>
    Matrix.of fun i j ↦
      if h : i.val < 2 ^ l then
        kronRowOneOne (scaledHaarMatrix l) ⟨i.val, h⟩ j
      else
        kronRowOneNegOne
          ((Real.sqrt (2 ^ l : ℝ)) • (1 : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ))
          ⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩ j

/-- **Normalized Haar transform matrix** of order `2 ^ l` obtained by evaluating Equations (2)–(3)
at `φ = e / 2 ^ l` (Equation (4), `main.tex:114-126`). -/
noncomputable def normHaarMatrix (l : ℕ) : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℝ :=
  Matrix.of fun v e ↦ haarFunction l v.val (dyadicGridPoint l e : ℝ)

/-! ### Entrywise characterizations and equivalence of the three Haar matrices -/

/-- Base entry formula for `unnormHaarMatrix 0 = [1]`. -/
@[simp]
theorem unnormHaarMatrix_zero_apply (i j : Fin (2 ^ 0)) : unnormHaarMatrix 0 i j = 1 := by
  simp [unnormHaarMatrix]

/-- Top-half entry formula for `unnormHaarMatrix (l + 1)` when `i.val < 2 ^ l`. -/
theorem unnormHaarMatrix_succ_of_lt {l : ℕ} {i : Fin (2 ^ (l + 1))} (hi : i.val < 2 ^ l)
    (j : Fin (2 ^ (l + 1))) :
    unnormHaarMatrix (l + 1) i j =
      unnormHaarMatrix l ⟨i.val, hi⟩ ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ := by
  simp [unnormHaarMatrix, hi]

/-- Bottom-half entry formula for `unnormHaarMatrix (l + 1)` when `2 ^ l ≤ i.val`. -/
theorem unnormHaarMatrix_succ_of_ge {l : ℕ} {i : Fin (2 ^ (l + 1))} (hi : 2 ^ l ≤ i.val)
    (j : Fin (2 ^ (l + 1))) :
    unnormHaarMatrix (l + 1) i j =
      if j.val / 2 = i.val - 2 ^ l then (if j.val % 2 = 0 then 1 else -1) else 0 := by
  have hlt : ¬(i.val < 2 ^ l) := by omega
  simp only [unnormHaarMatrix, Matrix.of_apply, hlt, ↓reduceDIte, kronRowOneNegOne_apply,
    Matrix.one_apply]
  by_cases h : j.val / 2 = i.val - 2 ^ l
  · have hfin : (⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩ : Fin (2 ^ l)) =
        ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ := by ext; exact h.symm
    simp [h, hfin]
  · have hfin : (⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩ : Fin (2 ^ l)) ≠
        ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ := fun heq ↦ h (congrArg Fin.val heq).symm
    simp [h, hfin]

/-- Top-half entry formula for `scaledHaarMatrix (l + 1)` when `i.val < 2 ^ l`. -/
theorem scaledHaarMatrix_succ_of_lt {l : ℕ} {i : Fin (2 ^ (l + 1))} (hi : i.val < 2 ^ l)
    (j : Fin (2 ^ (l + 1))) :
    scaledHaarMatrix (l + 1) i j =
      scaledHaarMatrix l ⟨i.val, hi⟩ ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ := by
  simp [scaledHaarMatrix, hi]

/-- Bottom-half entry formula for `scaledHaarMatrix (l + 1)` when `2 ^ l ≤ i.val`. -/
theorem scaledHaarMatrix_succ_of_ge {l : ℕ} {i : Fin (2 ^ (l + 1))} (hi : 2 ^ l ≤ i.val)
    (j : Fin (2 ^ (l + 1))) :
    scaledHaarMatrix (l + 1) i j =
      if j.val / 2 = i.val - 2 ^ l then
        Real.sqrt (2 ^ l : ℝ) * (if j.val % 2 = 0 then 1 else -1)
      else 0 := by
  have hlt : ¬(i.val < 2 ^ l) := by omega
  simp only [scaledHaarMatrix, Matrix.of_apply, hlt, ↓reduceDIte, kronRowOneNegOne_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : j.val / 2 = i.val - 2 ^ l
  · have hfin : (⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩ : Fin (2 ^ l)) =
        ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ := by ext; exact h.symm
    simp [h, hfin]
  · have hfin : (⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩ : Fin (2 ^ l)) ≠
        ⟨j.val / 2, by rw [pow_succ] at j; omega⟩ := fun heq ↦ h (congrArg Fin.val heq).symm
    simp [h, hfin]

/-- **Row-scaling relation**: `scaledHaarMatrix l` equals `unnormHaarMatrix l` with each positive
row `v ≥ 1` multiplied by `√(2 ^ Nat.log 2 v)`. -/
theorem scaledHaarMatrix_apply_eq_mul_unnorm (l : ℕ) (v e : Fin (2 ^ l)) :
    scaledHaarMatrix l v e =
      (if v.val = 0 then 1 else Real.sqrt (2 ^ Nat.log 2 v.val : ℝ)) *
        unnormHaarMatrix l v e := by
  induction l with
  | zero =>
    simp [scaledHaarMatrix, unnormHaarMatrix]
  | succ l ih =>
    by_cases hv : v.val < 2 ^ l
    · rw [scaledHaarMatrix_succ_of_lt hv, unnormHaarMatrix_succ_of_lt hv]
      exact ih ⟨v.val, hv⟩ ⟨e.val / 2, by rw [pow_succ] at e; omega⟩
    · have hvge : 2 ^ l ≤ v.val := by omega
      have hv_ne : v.val ≠ 0 := by have := Nat.two_pow_pos l; omega
      have hlog : Nat.log 2 v.val = l := Nat.log_eq_of_pow_le_of_lt_pow hvge v.isLt
      rw [scaledHaarMatrix_succ_of_ge hvge, unnormHaarMatrix_succ_of_ge hvge]
      simp only [hv_ne, ↓reduceIte, hlog]
      split_ifs <;> ring

/-- **Equivalence of Kronecker recursion (Equation (5)) and `TauCeti.unitInterval.haarFun`**:
evaluating `TauCeti.unitInterval.haarFun v` at the dyadic grid point `e / 2 ^ l` reproduces
`unnormHaarMatrix l v e`. -/
theorem unnormHaarMatrix_eq_tauCeti_haarFun (l : ℕ) (v e : Fin (2 ^ l)) :
    unnormHaarMatrix l v e = haarFun v.val (dyadicGridPoint l e) := by
  induction l with
  | zero =>
    simp [unnormHaarMatrix]
  | succ l ih =>
    by_cases hv : v.val < 2 ^ l
    · rw [unnormHaarMatrix_succ_of_lt hv,
        ih ⟨v.val, hv⟩ ⟨e.val / 2, by rw [pow_succ] at e; omega⟩]
      have hcell_eq : dyadicGridPoint (l + 1) e ∈ dyadicCell (2 ^ l + e.val / 2) ∧
          dyadicGridPoint l ⟨e.val / 2, by rw [pow_succ] at e; omega⟩ ∈
            dyadicCell (2 ^ l + e.val / 2) := by
        have hpos : 0 < 2 ^ l + e.val / 2 := by have := Nat.two_pow_pos l; omega
        have : e.val < 2 ^ (l + 1) := e.isLt
        have : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ, mul_comm]
        have hlt : 2 ^ l + e.val / 2 < 2 ^ (l + 1) := by omega
        have hlog : Nat.log 2 (2 ^ l + e.val / 2) = l :=
          Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) hlt
        simp only [dyadicCell_eq_preimage_cellIdx hpos, hlog, Nat.add_sub_cancel_left,
          Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rw [cellIdx_dyadicGridPoint_of_le (Nat.le_succ l)]
          simp
        · rw [cellIdx_dyadicGridPoint]
      exact haarFun_eq_of_mem_dyadicCell (by omega) hcell_eq.2 hcell_eq.1
    · have hvge : 2 ^ l ≤ v.val := by omega
      have hv1 : 1 ≤ v.val := by have := Nat.two_pow_pos l; omega
      have hlog_v : Nat.log 2 v.val = l := Nat.log_eq_of_pow_le_of_lt_pow hvge v.isLt
      have hlog_2v : Nat.log 2 (2 * v.val) = l + 1 := by
        rw [mul_comm 2 v.val, Nat.log_mul_base one_lt_two (by omega), hlog_v]
      have hlog_2v1 : Nat.log 2 (2 * v.val + 1) = l + 1 := by
        rw [log_two_mul_add_one hv1, hlog_v]
      have : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ, mul_comm]
      have hmem2v : dyadicGridPoint (l + 1) e ∈ dyadicCell (2 * v.val) ↔
          e.val / 2 = v.val - 2 ^ l ∧ e.val % 2 = 0 := by
        rw [dyadicCell_eq_preimage_cellIdx (by omega), hlog_2v, Set.mem_preimage,
          Set.mem_singleton_iff, cellIdx_dyadicGridPoint]
        have hsub : 2 * v.val - 2 ^ (l + 1) = 2 * (v.val - 2 ^ l) := by omega
        rw [hsub]
        omega
      have hmem2v1 : dyadicGridPoint (l + 1) e ∈ dyadicCell (2 * v.val + 1) ↔
          e.val / 2 = v.val - 2 ^ l ∧ e.val % 2 = 1 := by
        rw [dyadicCell_eq_preimage_cellIdx (by omega), hlog_2v1, Set.mem_preimage,
          Set.mem_singleton_iff, cellIdx_dyadicGridPoint]
        have hsub : 2 * v.val + 1 - 2 ^ (l + 1) = 2 * (v.val - 2 ^ l) + 1 := by omega
        rw [hsub]
        omega
      rw [unnormHaarMatrix_succ_of_ge hvge]
      by_cases hq : e.val / 2 = v.val - 2 ^ l
      · by_cases hmod : e.val % 2 = 0
        · simp only [hq, hmod, ↓reduceIte, haarFun_eq_one hv1 (hmem2v.mpr ⟨hq, hmod⟩)]
        · have hmod1 : e.val % 2 = 1 := by omega
          simp only [hq, hmod, ↓reduceIte, haarFun_eq_neg_one hv1 (hmem2v1.mpr ⟨hq, hmod1⟩)]
      · have hout : dyadicGridPoint (l + 1) e ∉ dyadicCell v.val := by
          rw [dyadicCell_eq_union hv1]
          rintro (h | h)
          · exact hq (hmem2v.mp h).1
          · exact hq (hmem2v1.mp h).1
        simp only [hq, ↓reduceIte, haarFun_eq_zero hv1 hout]

/-- **Equivalence of normalized and scaled Haar matrices**:
`normHaarMatrix l = (Real.sqrt (2 ^ l : ℝ))⁻¹ • scaledHaarMatrix l`. -/
theorem normHaarMatrix_eq_smul_scaledHaarMatrix (l : ℕ) :
    normHaarMatrix l = (Real.sqrt (2 ^ l : ℝ))⁻¹ • scaledHaarMatrix l := by
  ext v e
  simp only [normHaarMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [haarFunction_eq_tauCeti_haarFun, scaledHaarMatrix_apply_eq_mul_unnorm,
    unnormHaarMatrix_eq_tauCeti_haarFun, div_eq_mul_inv]
  ring

/-! ### Orthogonality (`H⁻¹ = Hᵀ`, `main.tex:234`), zero pattern, and top row (`main.tex:402`) -/

/-- **Row orthogonality of `scaledHaarMatrix`**:
`scaledHaarMatrix l * (scaledHaarMatrix l)ᵀ = (2 ^ l : ℝ) • 1`. -/
theorem scaledHaarMatrix_mul_transpose (l : ℕ) :
    scaledHaarMatrix l * (scaledHaarMatrix l)ᵀ = (2 ^ l : ℝ) • (1 : Matrix (Fin (2 ^ l)) _ ℝ) := by
  induction l with
  | zero =>
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    simp [scaledHaarMatrix, Matrix.mul_apply]
  | succ l ih =>
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← Equiv.sum_comp (finPowTwoProdEquiv l), Fintype.sum_prod_type]
    have hpair : ∀ k : Fin (2 ^ l),
        (∑ b : Fin 2, scaledHaarMatrix (l + 1) i (finPowTwoProdEquiv l (k, b)) *
            scaledHaarMatrix (l + 1) j (finPowTwoProdEquiv l (k, b))) =
          scaledHaarMatrix (l + 1) i ⟨2 * k.val, by rw [pow_succ]; omega⟩ *
            scaledHaarMatrix (l + 1) j ⟨2 * k.val, by rw [pow_succ]; omega⟩ +
          scaledHaarMatrix (l + 1) i ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩ *
            scaledHaarMatrix (l + 1) j ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩ := fun k ↦ by
      rw [Fin.sum_univ_two]
      simp [finPowTwoProdEquiv]
    simp_rw [hpair]
    by_cases hi : i.val < 2 ^ l <;> by_cases hj : j.val < 2 ^ l
    · have hterm : ∀ k : Fin (2 ^ l),
          scaledHaarMatrix (l + 1) i ⟨2 * k.val, by rw [pow_succ]; omega⟩ *
            scaledHaarMatrix (l + 1) j ⟨2 * k.val, by rw [pow_succ]; omega⟩ +
          scaledHaarMatrix (l + 1) i ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩ *
            scaledHaarMatrix (l + 1) j ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩ =
          2 * (scaledHaarMatrix l ⟨i.val, hi⟩ k * scaledHaarMatrix l ⟨j.val, hj⟩ k) := fun k ↦ by
        rw [scaledHaarMatrix_succ_of_lt hi, scaledHaarMatrix_succ_of_lt hj,
          scaledHaarMatrix_succ_of_lt hi, scaledHaarMatrix_succ_of_lt hj]
        have hk0 : (⟨2 * k.val / 2, by omega⟩ : Fin (2 ^ l)) = k := by ext; dsimp; omega
        have hk1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (2 ^ l)) = k := by ext; dsimp; omega
        rw [hk0, hk1]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hih := congrFun (congrFun ih ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hih
      rw [hih]
      have hij : (i = j) ↔ ((⟨i.val, hi⟩ : Fin (2 ^ l)) = ⟨j.val, hj⟩) := by simp [Fin.ext_iff]
      by_cases h : (⟨i.val, hi⟩ : Fin (2 ^ l)) = ⟨j.val, hj⟩
      · simp only [hij.mpr h, ↓reduceIte, pow_succ]; ring
      · simp only [h, mt hij.mp h, ↓reduceIte]; ring
    · have hjge : 2 ^ l ≤ j.val := by omega
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hne, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [scaledHaarMatrix_succ_of_lt hi, scaledHaarMatrix_succ_of_lt hi,
        scaledHaarMatrix_succ_of_ge hjge, scaledHaarMatrix_succ_of_ge hjge]
      have hdiv0 : 2 * k.val / 2 = k.val := by omega
      have hdiv1 : (2 * k.val + 1) / 2 = k.val := by omega
      have hmod0 : 2 * k.val % 2 = 0 := by omega
      have hmod1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
      simp only [hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte]
      split_ifs <;> ring
    · have hige : 2 ^ l ≤ i.val := by omega
      have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp only [hne, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [scaledHaarMatrix_succ_of_ge hige, scaledHaarMatrix_succ_of_ge hige,
        scaledHaarMatrix_succ_of_lt hj, scaledHaarMatrix_succ_of_lt hj]
      have hdiv0 : 2 * k.val / 2 = k.val := by omega
      have hdiv1 : (2 * k.val + 1) / 2 = k.val := by omega
      have hmod0 : 2 * k.val % 2 = 0 := by omega
      have hmod1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
      simp only [hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte]
      split_ifs <;> ring
    · have hige : 2 ^ l ≤ i.val := by omega
      have hjge : 2 ^ l ≤ j.val := by omega
      have hterm : ∀ k : Fin (2 ^ l),
          scaledHaarMatrix (l + 1) i ⟨2 * k.val, by rw [pow_succ]; omega⟩ *
            scaledHaarMatrix (l + 1) j ⟨2 * k.val, by rw [pow_succ]; omega⟩ +
          scaledHaarMatrix (l + 1) i ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩ *
            scaledHaarMatrix (l + 1) j ⟨2 * k.val + 1, by rw [pow_succ]; omega⟩ =
          if k.val = i.val - 2 ^ l ∧ k.val = j.val - 2 ^ l then (2 ^ (l + 1) : ℝ) else 0 :=
        fun k ↦ by
          rw [scaledHaarMatrix_succ_of_ge hige, scaledHaarMatrix_succ_of_ge hjge,
            scaledHaarMatrix_succ_of_ge hige, scaledHaarMatrix_succ_of_ge hjge]
          have hdiv0 : 2 * k.val / 2 = k.val := by omega
          have hdiv1 : (2 * k.val + 1) / 2 = k.val := by omega
          have hmod0 : 2 * k.val % 2 = 0 := by omega
          have hmod1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
          have hsq : Real.sqrt (2 ^ l : ℝ) * Real.sqrt (2 ^ l : ℝ) = (2 ^ l : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          simp only [hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte]
          split_ifs
          all_goals first
            | (exfalso; omega)
            | (rw [pow_succ]; linarith [hsq,
                show Real.sqrt (2 ^ l : ℝ) * 1 * (Real.sqrt (2 ^ l : ℝ) * 1) +
                    Real.sqrt (2 ^ l : ℝ) * -1 * (Real.sqrt (2 ^ l : ℝ) * -1) =
                    2 * (Real.sqrt (2 ^ l : ℝ) * Real.sqrt (2 ^ l : ℝ)) by ring])
            | ring
      simp_rw [hterm]
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ↓reduceIte, mul_one]
        let r : Fin (2 ^ l) := ⟨i.val - 2 ^ l, by rw [pow_succ] at i; omega⟩
        have hsum_eq : (∑ k : Fin (2 ^ l), if k.val = i.val - 2 ^ l then (2 ^ (l + 1) : ℝ) else 0) =
            ∑ k : Fin (2 ^ l), if k = r then (2 ^ (l + 1) : ℝ) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hk : k.val = i.val - 2 ^ l ↔ k = r := by simp [Fin.ext_iff, r]
            simp only [hk]
        rw [hsum_eq, Finset.sum_ite_eq']
        simp
      · simp only [hij, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : ¬(k.val = i.val - 2 ^ l ∧ k.val = j.val - 2 ^ l) := by
          rintro ⟨h1, h2⟩
          exact hij (Fin.ext (by omega))
        simp only [hnot, ↓reduceIte]

/-- **Normalized Haar matrix orthogonality** (`H * Hᵀ = 1`, `main.tex:234`). -/
theorem normHaarMatrix_mul_transpose (l : ℕ) :
    normHaarMatrix l * (normHaarMatrix l)ᵀ = 1 := by
  rw [normHaarMatrix_eq_smul_scaledHaarMatrix, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, scaledHaarMatrix_mul_transpose, smul_smul]
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hsq : Real.sqrt (2 ^ l : ℝ) * Real.sqrt (2 ^ l : ℝ) = (2 ^ l : ℝ) :=
    Real.mul_self_sqrt hpos.le
  have hc : (Real.sqrt (2 ^ l : ℝ))⁻¹ * (Real.sqrt (2 ^ l : ℝ))⁻¹ * (2 ^ l : ℝ) = 1 := by
    rw [← mul_inv, hsq, inv_mul_cancel₀ hpos.ne']
  rw [hc, one_smul]

/-- **Normalized Haar matrix left-orthogonality** (`Hᵀ * H = 1`, `main.tex:234`). -/
theorem normHaarMatrix_transpose_mul (l : ℕ) :
    (normHaarMatrix l)ᵀ * normHaarMatrix l = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (normHaarMatrix_mul_transpose l)

/-- **Column orthogonality of `scaledHaarMatrix`**:
`(scaledHaarMatrix l)ᵀ * scaledHaarMatrix l = (2 ^ l : ℝ) • 1`. -/
theorem scaledHaarMatrix_transpose_mul (l : ℕ) :
    (scaledHaarMatrix l)ᵀ * scaledHaarMatrix l = (2 ^ l : ℝ) • (1 : Matrix (Fin (2 ^ l)) _ ℝ) := by
  have h := normHaarMatrix_transpose_mul l
  rw [normHaarMatrix_eq_smul_scaledHaarMatrix, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul] at h
  have hpos : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
  have hsq : Real.sqrt (2 ^ l : ℝ) * Real.sqrt (2 ^ l : ℝ) = (2 ^ l : ℝ) :=
    Real.mul_self_sqrt hpos.le
  have hmul := congrArg (fun M ↦ (2 ^ l : ℝ) • M) h
  rw [smul_smul, ← mul_inv, hsq, mul_inv_cancel₀ hpos.ne', one_smul] at hmul
  exact hmul

/-- **Zero-pattern equivalence**: `scaledHaarMatrix l` and `unnormHaarMatrix l` vanish at the exact
same entries. -/
theorem scaledHaarMatrix_eq_zero_iff_unnorm (l : ℕ) (v e : Fin (2 ^ l)) :
    scaledHaarMatrix l v e = 0 ↔ unnormHaarMatrix l v e = 0 := by
  rw [scaledHaarMatrix_apply_eq_mul_unnorm, mul_eq_zero]
  have hpos : (if v.val = 0 then (1 : ℝ) else Real.sqrt (2 ^ Nat.log 2 v.val : ℝ)) ≠ 0 := by
    split_ifs
    · norm_num
    · exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  exact ⟨fun h ↦ h.resolve_left hpos, Or.inr⟩

/-- **Zero-pattern equivalence**: `normHaarMatrix l` and `scaledHaarMatrix l` vanish at the exact
same entries. -/
theorem normHaarMatrix_eq_zero_iff_scaled (l : ℕ) (v e : Fin (2 ^ l)) :
    normHaarMatrix l v e = 0 ↔ scaledHaarMatrix l v e = 0 := by
  rw [normHaarMatrix_eq_smul_scaledHaarMatrix, Matrix.smul_apply, smul_eq_mul, mul_eq_zero]
  have hpos : (Real.sqrt (2 ^ l : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  exact ⟨fun h ↦ h.resolve_left hpos, Or.inr⟩

/-- **Top row property (Section 5.3.2, `main.tex:402`)**: the top row of `unnormHaarMatrix l`
consists solely of `+1`. -/
theorem unnormHaarMatrix_top_row (l : ℕ) (j : Fin (2 ^ l)) :
    unnormHaarMatrix l ⟨0, Nat.two_pow_pos l⟩ j = 1 := by
  induction l with
  | zero => simp [unnormHaarMatrix]
  | succ l ih =>
    rw [unnormHaarMatrix_succ_of_lt (Nat.two_pow_pos l)]
    exact ih ⟨j.val / 2, by rw [pow_succ] at j; omega⟩

/-- **Top row property (Section 5.3.2, `main.tex:402`)**: the top row of `scaledHaarMatrix l`
consists solely of `+1`. -/
theorem scaledHaarMatrix_top_row (l : ℕ) (j : Fin (2 ^ l)) :
    scaledHaarMatrix l ⟨0, Nat.two_pow_pos l⟩ j = 1 := by
  rw [scaledHaarMatrix_apply_eq_mul_unnorm, unnormHaarMatrix_top_row]
  simp

/-- **Counterexample to orthogonality of the un-normalized Equation (5) matrix at `l = 2`**:
for `N = 2 ^ 2 = 4`, `(H * Hᵀ)_{2, 2} = 2`, so neither `H * Hᵀ = 1` nor `H * Hᵀ = 4 • 1` holds. -/
theorem unnormHaarMatrix_not_orthogonal_two :
    (unnormHaarMatrix 2 * (unnormHaarMatrix 2)ᵀ) ⟨2, by decide⟩ ⟨2, by decide⟩ = 2 ∧
      unnormHaarMatrix 2 * (unnormHaarMatrix 2)ᵀ ≠ 1 ∧
      unnormHaarMatrix 2 * (unnormHaarMatrix 2)ᵀ ≠ (4 : ℝ) • 1 := by
  have h22 : (unnormHaarMatrix 2 * (unnormHaarMatrix 2)ᵀ) ⟨2, by decide⟩ ⟨2, by decide⟩ = 2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    have hsum :
        (∑ j : Fin (2 ^ 2), unnormHaarMatrix 2 ⟨2, by decide⟩ j *
            unnormHaarMatrix 2 ⟨2, by decide⟩ j) =
          unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨0, by decide⟩ *
            unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨0, by decide⟩ +
          unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨1, by decide⟩ *
            unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨1, by decide⟩ +
          unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨2, by decide⟩ *
            unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨2, by decide⟩ +
          unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨3, by decide⟩ *
            unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨3, by decide⟩ := by
      rw [← Equiv.sum_comp (finCongr (by decide : 4 = 2 ^ 2)), Fin.sum_univ_four]
      rfl
    rw [hsum]
    have h0 : unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 := by
      rw [unnormHaarMatrix_succ_of_ge (by decide)]; norm_num
    have h1 : unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨1, by decide⟩ = -1 := by
      rw [unnormHaarMatrix_succ_of_ge (by decide)]; norm_num
    have h2 : unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨2, by decide⟩ = 0 := by
      rw [unnormHaarMatrix_succ_of_ge (by decide)]; norm_num
    have h3 : unnormHaarMatrix 2 ⟨2, by decide⟩ ⟨3, by decide⟩ = 0 := by
      rw [unnormHaarMatrix_succ_of_ge (by decide)]; norm_num
    rw [h0, h1, h2, h3]
    norm_num
  refine ⟨h22, ?_, ?_⟩
  · intro heq
    have := congrFun (congrFun heq ⟨2, by decide⟩) ⟨2, by decide⟩
    rw [h22] at this
    norm_num at this
  · intro heq
    have := congrFun (congrFun heq ⟨2, by decide⟩) ⟨2, by decide⟩
    rw [h22] at this
    norm_num at this

end Papers.arxiv_2304_03579
