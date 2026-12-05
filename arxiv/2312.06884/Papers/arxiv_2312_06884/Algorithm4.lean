module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06884.InverseBFGS
public import Papers.arxiv_2312_06884.ModifiedShift
public import Papers.arxiv_2312_06884.MoreSorensen
public import Papers.arxiv_2312_06884.PhaseTwoCG
public import Papers.arxiv_2312_06884.RankOneUpdate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `LDLtr` Trust-Region Quasi-Newton Iteration and Two-Stage `TGTᵀ` Factor Updates

Formalization of Sections 3, 3.2, and 4 of Johannes J. Brust and Philip E. Gill,
*"An $LDL^T$ Trust-Region Quasi-Newton Method"*, `arXiv:2312.06884v1`, under standard Lean axioms.

## Main declarations

- **Two-stage `TGTᵀ` inverse BFGS updates**: `tgtBfgsUpdate`, `tgtBfgsUpdate_spec`,
  `safeTgtBfgsUpdate`, `safeTgtBfgsUpdate_spec`.
- **`LDLtr` thresholds, iterate, Phase 1 dispatch, step, and iteration**:
  `ldlTrInitPhi`, `ldlTrInitPhi_mem_Icc`, `gammaUpdate`, `gammaUpdate_mem_Icc`,
  `gammaUpdate_of_not_initImproved`, `gammaUpdate_of_zero_iMax`,
  `gammaUpdate_of_first_contraction_failed`, `gammaUpdate_of_all_improved`,
  `gammaUpdate_of_interior_failed`, `LDLtrThresholds`, `LDLtrIterate`,
  `LDLtrIterate.HasPosFactors`, `ldlTrInit`, `hasPosFactors_ldlTrInit`, `ldlTrRatio`,
  `ldlTrPhaseOne`, `ldlTrPhaseOne_isTrBallKKT`, `ldlTrPhaseOne_isModShiftKKT`,
  `ldlTrTrialStep`, `ldlTrStep`, `ldlTrStep_eq_phaseOne_of_smallDim_zero_iAlg3`,
  `hasPosFactors_ldlTrStep`, `ldlTrStep_nonincreasing`, `ldlTrIter`,
  `hasPosFactors_ldlTrIter`, `ldlTrIter_antitone`.

## Source correspondence

- `article.tex` (`arXiv:2312.06884v1`):
  - Section 2.6 (`\label{eq:bfgsup1}`–`\label{eq:bfgsup2}`), Section 3 (Algorithm 4, line 488),
    and Section 3.2 (line 574): `tgtBfgsUpdate`, `safeTgtBfgsUpdate`.
  - Section 3 (Algorithm 4, lines 449–492, 545–550) and Section 4 (lines 579–582):
    `ldlTrInitPhi`, `gammaUpdate`, `LDLtrThresholds`, `LDLtrIterate`, `ldlTrInit`, `ldlTrRatio`,
    `ldlTrPhaseOne`, `ldlTrStep`, `ldlTrIter`.

## Formalization Notes

- In `arXiv:2312.06884v1` (`article.tex`, Section 3.1, line 554), prose writes `n < n_max` for
  Algorithm 1, whereas Algorithm 4 line 460 branches on `n_max < n` vs `n ≤ n_max`.
  See `Papers.arxiv_2312_06884.Algorithm4Examples` for the Algorithm 4 ratio and threshold
  counterexamples (`alg4_paper_ratio_neg_on_exact_quadratic`,
  `alg4_stalling_at_nonstationary_iterate`).
-/

public section

namespace Papers.arxiv_2312_06884

open Optimization Filter Matrix Set
open scoped Topology RealInnerProductSpace

/-! ### 1. Two-Stage `TGTᵀ` Inverse BFGS Factor Updates -/

section TwoStageTGT
variable {n : ℕ}

/-- Two-stage inverse BFGS rank-two update of an upper-triangular factorization `T diag(g) Tᵀ`,
applying `tgtRankOneUpdate` sequentially with `(bfgsVecA1, bfgsAlpha1)` and
`(bfgsVecA2, bfgsAlpha2)`. -/
noncomputable def tgtBfgsUpdate (T : Matrix (Fin n) (Fin n) ℝ) (g s y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
  let H := T * Matrix.diagonal g * Tᵀ
  let stage1 := tgtRankOneUpdate T g (bfgsVecA1 H s y) (bfgsAlpha1 H s y)
  tgtRankOneUpdate stage1.1 stage1.2 (bfgsVecA2 H y) (bfgsAlpha2 H s y)
theorem tgtBfgsUpdate_def (T : Matrix (Fin n) (Fin n) ℝ) (g s y : Fin n → ℝ) :
    tgtBfgsUpdate T g s y =
      let H := T * Matrix.diagonal g * Tᵀ
      let stage1 := tgtRankOneUpdate T g (bfgsVecA1 H s y) (bfgsAlpha1 H s y)
      tgtRankOneUpdate stage1.1 stage1.2 (bfgsVecA2 H y) (bfgsAlpha2 H s y) := by rfl

/-- Exact specification of `tgtBfgsUpdate`: when `T` is upper unitriangular, `g > 0`, and
`0 < y ⬝ᵥ s`, the updated factors remain upper unitriangular with strictly positive diagonal
and reconstruct `bfgsInvUpdate (T * diagonal g * Tᵀ) s y`. -/
theorem tgtBfgsUpdate_spec {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperUnitriangular)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) {s y : Fin n → ℝ} (hys : 0 < dotProduct y s) :
    let H := T * Matrix.diagonal g * Tᵀ
    let res := tgtBfgsUpdate T g s y
    res.1.IsUpperUnitriangular ∧ (∀ j, 0 < res.2 j) ∧
      res.1 * Matrix.diagonal res.2 * res.1ᵀ = bfgsInvUpdate H s y := by
  intro H res
  have hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr hT.isUnit_det
  have hH_pd : H.PosDef := (posDef_tgt_iff hT_unit g).mpr hg
  have hs1 : 0 < 1 + bfgsAlpha1 H s y * ∑ j : Fin n, (T⁻¹ *ᵥ bfgsVecA1 H s y) j ^ 2 / g j :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (bfgsAlpha1_pos hH_pd hys).le
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hg j).le))
  obtain ⟨hT1, hg1, hfac1⟩ := tgtRankOneUpdate_spec hT hg (bfgsVecA1 H s y) hs1
  set stage1 := tgtRankOneUpdate T g (bfgsVecA1 H s y) (bfgsAlpha1 H s y)
  have hsum := dotProduct_add_mulVec_pos_of_posDef hH_pd hys
  have hfac1_eq : stage1.1 * Matrix.diagonal stage1.2 * stage1.1ᵀ = bfgsInvHalfStep H s y := by
    rw [hfac1, bfgsInvHalfStep_def]
  have hs2 : 0 < 1 + bfgsAlpha2 H s y *
      ∑ j : Fin n, (stage1.1⁻¹ *ᵥ bfgsVecA2 H y) j ^ 2 / stage1.2 j :=
    one_add_mul_sum_sq_div_pos_of_posDef hT1 hg1 (bfgsVecA2 H y)
      (hfac1_eq.symm ▸ (posDef_bfgsInvUpdate_twoStage hH_pd hys).2)
  obtain ⟨hT2, hg2, hfac2⟩ := tgtRankOneUpdate_spec hT1 hg1 (bfgsVecA2 H y) hs2
  refine ⟨hT2, hg2, ?_⟩
  change (tgtRankOneUpdate stage1.1 stage1.2 (bfgsVecA2 H y) (bfgsAlpha2 H s y)).1 *
      Matrix.diagonal (tgtRankOneUpdate stage1.1 stage1.2 (bfgsVecA2 H y) (bfgsAlpha2 H s y)).2 *
      (tgtRankOneUpdate stage1.1 stage1.2 (bfgsVecA2 H y) (bfgsAlpha2 H s y)).1ᵀ =
    bfgsInvUpdate H s y
  rw [hfac2, hfac1_eq,
    bfgsInvHalfStep_add_rankOne_eq_bfgsInvUpdate hH_pd.isHermitian.isSymm hys.ne' hsum.ne']

/-- Curvature-safeguarded `TGTᵀ` inverse BFGS update: applies `tgtBfgsUpdate` when `0 < y ⬝ᵥ s`,
and leaves `(T, g)` unchanged otherwise. -/
noncomputable def safeTgtBfgsUpdate (T : Matrix (Fin n) (Fin n) ℝ) (g s y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
  if 0 < dotProduct y s then tgtBfgsUpdate T g s y else (T, g)
theorem safeTgtBfgsUpdate_def (T : Matrix (Fin n) (Fin n) ℝ) (g s y : Fin n → ℝ) :
    safeTgtBfgsUpdate T g s y =
      if 0 < dotProduct y s then tgtBfgsUpdate T g s y else (T, g) := by rfl
theorem safeTgtBfgsUpdate_of_pos (T : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    {s y : Fin n → ℝ} (hys : 0 < dotProduct y s) :
    safeTgtBfgsUpdate T g s y = tgtBfgsUpdate T g s y := ite_eq_left_iff.mpr fun h ↦ (h hys).elim
theorem safeTgtBfgsUpdate_of_not_pos (T : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    {s y : Fin n → ℝ} (hys : ¬ (0 < dotProduct y s)) :
    safeTgtBfgsUpdate T g s y = (T, g) := ite_eq_right_iff.mpr fun h ↦ (hys h).elim

/-- `safeTgtBfgsUpdate` unconditionally preserves upper unitriangularity of `T`, strict
positivity of `g`, and positive definiteness of `T * diagonal g * Tᵀ`. -/
theorem safeTgtBfgsUpdate_spec {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperUnitriangular)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (s y : Fin n → ℝ) :
    let res := safeTgtBfgsUpdate T g s y
    res.1.IsUpperUnitriangular ∧ (∀ j, 0 < res.2 j) ∧
      (res.1 * Matrix.diagonal res.2 * res.1ᵀ).PosDef := by
  dsimp only; by_cases hys : 0 < dotProduct y s
  · rw [safeTgtBfgsUpdate_of_pos T g hys]
    obtain ⟨hT', hg', -⟩ := tgtBfgsUpdate_spec hT hg hys
    have hT'_unit : IsUnit (tgtBfgsUpdate T g s y).1 :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hT'.isUnit_det
    exact ⟨hT', hg', (posDef_tgt_iff hT'_unit _).mpr hg'⟩
  · rw [safeTgtBfgsUpdate_of_not_pos T g hys]
    have hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr hT.isUnit_det
    exact ⟨hT, hg, (posDef_tgt_iff hT_unit g).mpr hg⟩
end TwoStageTGT

/-! ### 2. `LDLtr` Thresholds, Iterate, Phase 1 Dispatch, Step, and Iteration -/

section LDLtrIteration
variable {n : ℕ}

/-- Clamped initial inverse-Hessian scale `φ = min(max(1 / 100, 1 / ‖g₀‖₂), 10000)`. -/
noncomputable def ldlTrInitPhi (g0 : Fin n → ℝ) : ℝ :=
  min (max (1 / 100) (1 / ‖WithLp.toLp 2 g0‖)) 10000
theorem ldlTrInitPhi_def (g0 : Fin n → ℝ) :
    ldlTrInitPhi g0 = min (max (1 / 100) (1 / ‖WithLp.toLp 2 g0‖)) 10000 := by rfl
theorem ldlTrInitPhi_mem_Icc (g0 : Fin n → ℝ) :
    1 / 100 ≤ ldlTrInitPhi g0 ∧ ldlTrInitPhi g0 ≤ 10000 := by
  rw [ldlTrInitPhi_def]; exact ⟨le_min (le_max_left _ _) (by norm_num), min_le_right _ _⟩

/-- Adaptive shift-backtracking contraction factor update: given whether the initial shifted
step `σ₀` improved `f` (`initImproved`), the largest accepted contraction index `bestIdx`, and
maximum contraction budget `iMax`, doubles `γ` when `0 < iMax`, `initImproved = true`, and
`bestIdx = 0` (`σ₀` improved `f` but `γ σ₀` did not), halves `γ` when `0 < iMax`,
`initImproved = true`, and `bestIdx = iMax` (all `0 .. iMax` trials improved `f`), leaves `γ`
unchanged otherwise, and clamps the result to `[γMin, γMax]`. -/
noncomputable def gammaUpdate (γ γMin γMax : ℝ) (initImproved : Bool)
    (bestIdx iMax : ℕ) : ℝ :=
  let raw :=
    if initImproved = true ∧ 0 < iMax then
      if bestIdx = 0 then 2 * γ
      else if bestIdx = iMax then γ / 2
      else γ
    else γ
  max (min raw γMax) γMin
theorem gammaUpdate_def (γ γMin γMax : ℝ) (initImproved : Bool) (bestIdx iMax : ℕ) :
    gammaUpdate γ γMin γMax initImproved bestIdx iMax =
      let raw :=
        if initImproved = true ∧ 0 < iMax then
          if bestIdx = 0 then 2 * γ
          else if bestIdx = iMax then γ / 2
          else γ
        else γ
      max (min raw γMax) γMin := by rfl
theorem gammaUpdate_mem_Icc (γ : ℝ) {γMin γMax : ℝ} (hγ : γMin ≤ γMax)
    (initImproved : Bool) (bestIdx iMax : ℕ) :
    γMin ≤ gammaUpdate γ γMin γMax initImproved bestIdx iMax ∧
      gammaUpdate γ γMin γMax initImproved bestIdx iMax ≤ γMax := by
  rw [gammaUpdate_def]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) hγ⟩
theorem gammaUpdate_of_not_initImproved (γ γMin γMax : ℝ) (bestIdx iMax : ℕ) :
    gammaUpdate γ γMin γMax false bestIdx iMax = max (min γ γMax) γMin := by
  simp [gammaUpdate_def]
theorem gammaUpdate_of_zero_iMax (γ γMin γMax : ℝ) (initImproved : Bool) (bestIdx : ℕ) :
    gammaUpdate γ γMin γMax initImproved bestIdx 0 = max (min γ γMax) γMin := by
  simp [gammaUpdate_def]
theorem gammaUpdate_of_first_contraction_failed (γ γMin γMax : ℝ) {iMax : ℕ} (hiMax : 0 < iMax) :
    gammaUpdate γ γMin γMax true 0 iMax = max (min (2 * γ) γMax) γMin := by
  simp [gammaUpdate_def, hiMax]
theorem gammaUpdate_of_all_improved (γ γMin γMax : ℝ) {iMax : ℕ} (hiMax : 0 < iMax) :
    gammaUpdate γ γMin γMax true iMax iMax = max (min (γ / 2) γMax) γMin := by
  simp [gammaUpdate_def, hiMax, hiMax.ne']
theorem gammaUpdate_of_interior_failed (γ γMin γMax : ℝ) {bestIdx iMax : ℕ}
    (hb0 : 0 < bestIdx) (hbi : bestIdx < iMax) :
    gammaUpdate γ γMin γMax true bestIdx iMax = max (min γ γMax) γMin := by
  simp [gammaUpdate_def, lt_trans hb0 hbi, hb0.ne', hbi.ne]

/-- Step-acceptance, trust-region radius, safeguarding, and budget thresholds for `LDLtr`. -/
@[ext] structure LDLtrThresholds where
  /-- Step acceptance, very-successful, expansion, contraction, and `γ`/stopping thresholds. -/
  (c1 c2 c3 c4 c5 c6 c7 γ0 γMin γMax ε : ℝ)
  /-- Dimension cutoff `nMax`, outer budget `kMax`, and inner backtracking budget `iAlg3Max`. -/
  (nMax kMax iAlg3Max : ℕ)
  (hc1 : 0 < c1) (hc12 : c1 ≤ c2) (hc3 : 0 < c3) (hc3_lt : c3 < 1) (hc4 : 1 < c4)
  (hc5 : 0 < c5) (hc56 : c5 ≤ c6) (hc62 : c6 ≤ c2) (hc7 : 0 < c7) (hc7_lt : c7 < 1)
  (hγMin : 0 < γMin) (hγMax : γMax < 1) (hγ0_lo : γMin ≤ γ0) (hγ0_hi : γ0 ≤ γMax) (hε : 0 < ε)

/-- Outer iterate of the `LDLtr` trust-region quasi-Newton method in dimension `n`. -/
@[ext] structure LDLtrIterate (n : ℕ) where
  /-- Current primal point `x_k ∈ ℝ^n`. -/
  x : Fin n → ℝ
  /-- Upper unitriangular inverse factor `T_k = (L_kᵀ)⁻¹`. -/
  T : Matrix (Fin n) (Fin n) ℝ
  /-- Diagonal entries of the inverse factor `G_k = diagonal gInv = D_k⁻¹`. -/
  gInv : Fin n → ℝ
  /-- Current trust-region radius `Δ_k > 0` and shift-backtracking factor `γ_k ∈ [γMin, γMax]`. -/
  (Δ γ : ℝ)
  /-- Outer iteration counter `k`. -/
  iter : ℕ

/-- Factor positivity, upper unitriangularity, positive radius, and clamped `γ` invariant. -/
def LDLtrIterate.HasPosFactors (it : LDLtrIterate n) (cfg : LDLtrThresholds) : Prop :=
  it.T.IsUpperUnitriangular ∧ (∀ i, 0 < it.gInv i) ∧ 0 < it.Δ ∧
    cfg.γMin ≤ it.γ ∧ it.γ ≤ cfg.γMax
theorem LDLtrIterate.hasPosFactors_def (it : LDLtrIterate n) (cfg : LDLtrThresholds) :
    it.HasPosFactors cfg = (it.T.IsUpperUnitriangular ∧ (∀ i, 0 < it.gInv i) ∧ 0 < it.Δ ∧
      cfg.γMin ≤ it.γ ∧ it.γ ≤ cfg.γMax) := by rfl
@[simp, grind =] theorem LDLtrIterate.hasPosFactors_iff (it : LDLtrIterate n)
    (cfg : LDLtrThresholds) :
    it.HasPosFactors cfg ↔ it.T.IsUpperUnitriangular ∧ (∀ i, 0 < it.gInv i) ∧ 0 < it.Δ ∧
      cfg.γMin ≤ it.γ ∧ it.γ ≤ cfg.γMax := by rfl

/-- Initial `LDLtr` iterate with `T₀ = 1` and `gInv₀ = fun _ ↦ ldlTrInitPhi g0`. -/
noncomputable def ldlTrInit (cfg : LDLtrThresholds) (x0 g0 : Fin n → ℝ) (Δ0 : ℝ) :
    LDLtrIterate n :=
  { x := x0, T := 1, gInv := fun _ ↦ ldlTrInitPhi g0, Δ := Δ0, γ := cfg.γ0, iter := 0 }
theorem ldlTrInit_def (cfg : LDLtrThresholds) (x0 g0 : Fin n → ℝ) (Δ0 : ℝ) :
    ldlTrInit cfg x0 g0 Δ0 =
      { x := x0, T := 1, gInv := fun _ ↦ ldlTrInitPhi g0, Δ := Δ0, γ := cfg.γ0, iter := 0 } := by
  rfl
theorem hasPosFactors_ldlTrInit (cfg : LDLtrThresholds) (x0 g0 : Fin n → ℝ) {Δ0 : ℝ}
    (hΔ : 0 < Δ0) : (ldlTrInit cfg x0 g0 Δ0).HasPosFactors cfg :=
  ⟨Matrix.isUpperUnitriangular_one,
    fun _ ↦ lt_of_lt_of_le (by norm_num) (ldlTrInitPhi_mem_Icc g0).1,
    hΔ, cfg.hγ0_lo, cfg.hγ0_hi⟩

/-- Sign-corrected trust-region actual-to-predicted reduction ratio
`(f x - f (x + s)) / trPredDec B g s`. -/
noncomputable def ldlTrRatio (f : (Fin n → ℝ) → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x g s : Fin n → ℝ) : ℝ := (f x - f (x + s)) / trPredDec B g s
theorem ldlTrRatio_def (f : (Fin n → ℝ) → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x g s : Fin n → ℝ) : ldlTrRatio f B x g s = (f x - f (x + s)) / trPredDec B g s := by rfl

/-- Any direct `LDLᵀ` matrix reconstructed as `(Tᵀ)⁻¹ * diagonal d * T⁻¹` is real symmetric. -/
theorem isHermitian_inv_transpose_mul_diagonal_mul_inv (T : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) : ((Tᵀ)⁻¹ * Matrix.diagonal d * T⁻¹).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change ((Tᵀ)⁻¹ * Matrix.diagonal d * T⁻¹)ᵀ = (Tᵀ)⁻¹ * Matrix.diagonal d * T⁻¹
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.diagonal_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    Matrix.mul_assoc]
private lemma isUnit_transpose_inv {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperUnitriangular) :
    IsUnit (Tᵀ)⁻¹ := by
  have hdet : IsUnit Tᵀ.det := by rw [Matrix.det_transpose]; exact hT.isUnit_det
  exact ⟨⟨(Tᵀ)⁻¹, Tᵀ, Matrix.nonsing_inv_mul Tᵀ hdet, Matrix.mul_nonsing_inv Tᵀ hdet⟩, rfl⟩
private lemma posDef_direct_of_posFactors {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i) :
    ((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) * T⁻¹).PosDef := by
  have hconj := (posDef_ldlt_iff (isUnit_transpose_inv hT) (fun i ↦ (gInv i)⁻¹)).mpr
    fun i ↦ inv_pos.mpr (hgInv i)
  rwa [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose] at hconj
private lemma direct_mulVec_s0_eq_neg_grad {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i)
    (g : Fin n → ℝ) :
    ((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) * T⁻¹) *ᵥ
        (-((T * Matrix.diagonal gInv * Tᵀ) *ᵥ g)) = -g := by
  have hLT : ((Tᵀ)⁻¹)ᵀ * T = 1 := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_mul T hT.isUnit_det]
  have hmul := ldlt_mul_tgt_eq_one hLT fun i ↦ inv_mul_cancel₀ (hgInv i).ne'
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose] at hmul
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Phase 1 shift and trial-step computation: forms `s₀ = -(T * diagonal gInv * Tᵀ *ᵥ g)` and,
whenever `(∃ i, gInv i ≤ 0) ∨ Δ < ‖s₀‖₂`, extracts `(s⁺, σ⁺)` via `exists_isModShiftKKT` when
`cfg.nMax < n` and via `exists_isTrBallKKT_posSemidef_of_isHermitian` when `n ≤ cfg.nMax`;
otherwise returns `(s₀, 0)`. -/
noncomputable def ldlTrPhaseOne (cfg : LDLtrThresholds) (T : Matrix (Fin n) (Fin n) ℝ)
    (gInv g : Fin n → ℝ) (Δ : ℝ) : (Fin n → ℝ) × ℝ :=
  let s0 := -((T * Matrix.diagonal gInv * Tᵀ) *ᵥ g)
  let d := fun i ↦ (gInv i)⁻¹
  if (∃ i, gInv i ≤ 0) ∨ Δ < ‖WithLp.toLp 2 s0‖ then
    if cfg.nMax < n then
      @dite ((Fin n → ℝ) × ℝ) (T.IsUpperUnitriangular ∧ 0 < Δ) (Classical.propDecidable _)
        (fun h ↦
          let hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr h.1.isUnit_det
          let hEx := exists_isModShiftKKT (L := (Tᵀ)⁻¹) (T := T)
            (by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
              Matrix.nonsing_inv_mul T h.1.isUnit_det])
            d (fun i ↦ diagGramDiag_pos_of_isUnit hT_unit i) g h.2
          (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx)))
        (fun _ ↦ (s0, 0))
    else
      @dite ((Fin n → ℝ) × ℝ) (T.IsUpperUnitriangular ∧ 0 < Δ) (Classical.propDecidable _)
        (fun h ↦
          let hEx := exists_isTrBallKKT_posSemidef_of_isHermitian
            (isHermitian_inv_transpose_mul_diagonal_mul_inv T d) g h.2
          (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx)))
        (fun _ ↦ (s0, 0))
  else (s0, 0)

/-- Definitional formula for `ldlTrPhaseOne`. -/
theorem ldlTrPhaseOne_def (cfg : LDLtrThresholds) (T : Matrix (Fin n) (Fin n) ℝ)
    (gInv g : Fin n → ℝ) (Δ : ℝ) :
    ldlTrPhaseOne cfg T gInv g Δ =
      let s0 := -((T * Matrix.diagonal gInv * Tᵀ) *ᵥ g)
      let d := fun i ↦ (gInv i)⁻¹
      if (∃ i, gInv i ≤ 0) ∨ Δ < ‖WithLp.toLp 2 s0‖ then
        if cfg.nMax < n then
          @dite ((Fin n → ℝ) × ℝ) (T.IsUpperUnitriangular ∧ 0 < Δ) (Classical.propDecidable _)
            (fun h ↦
              let hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr h.1.isUnit_det
              let hEx := exists_isModShiftKKT (L := (Tᵀ)⁻¹) (T := T)
                (by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
                  Matrix.nonsing_inv_mul T h.1.isUnit_det])
                d (fun i ↦ diagGramDiag_pos_of_isUnit hT_unit i) g h.2
              (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx)))
            (fun _ ↦ (s0, 0))
        else
          @dite ((Fin n → ℝ) × ℝ) (T.IsUpperUnitriangular ∧ 0 < Δ) (Classical.propDecidable _)
            (fun h ↦
              let hEx := exists_isTrBallKKT_posSemidef_of_isHermitian
                (isHermitian_inv_transpose_mul_diagonal_mul_inv T d) g h.2
              (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx)))
            (fun _ ↦ (s0, 0))
      else (s0, 0) := by rfl

/-- When `n ≤ cfg.nMax`, `T.IsUpperUnitriangular`, `∀ i, 0 < gInv i`, and `0 < Δ`,
`ldlTrPhaseOne` always returns a Moré–Sorensen KKT pair `(s⁺, σ⁺)` with positive semidefinite
shifted Hessian `B + σ⁺ • 1`. -/
theorem ldlTrPhaseOne_isTrBallKKT {cfg : LDLtrThresholds} (hn : n ≤ cfg.nMax)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperUnitriangular)
    {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i) (g : Fin n → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    let ph1 := ldlTrPhaseOne cfg T gInv g Δ
    let d := fun i ↦ (gInv i)⁻¹
    let B := (Tᵀ)⁻¹ * Matrix.diagonal d * T⁻¹
    IsTrBallKKT B g Δ ph1.1 ph1.2 ∧ (B + ph1.2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  intro ph1 d B
  have hnot_lt : ¬ (cfg.nMax < n) := not_lt.mpr hn
  have hcond : T.IsUpperUnitriangular ∧ 0 < Δ := ⟨hT, hΔ⟩
  let s0 := -((T * Matrix.diagonal gInv * Tᵀ) *ᵥ g)
  by_cases hbranch : (∃ i, gInv i ≤ 0) ∨ Δ < ‖WithLp.toLp 2 s0‖
  · have hph1 : ph1 =
        let hEx := exists_isTrBallKKT_posSemidef_of_isHermitian
          (isHermitian_inv_transpose_mul_diagonal_mul_inv T d) g hΔ
        (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx)) := by
      dsimp only [ph1, ldlTrPhaseOne]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hbranch).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnot_lt h).elim]
      split_ifs; rfl
    rw [hph1]
    exact Classical.choose_spec (Classical.choose_spec
      (exists_isTrBallKKT_posSemidef_of_isHermitian
        (isHermitian_inv_transpose_mul_diagonal_mul_inv T d) g hΔ))
  · have hph1 : ph1 = (s0, 0) := by
      dsimp only [ph1, ldlTrPhaseOne]; exact ite_eq_right_iff.mpr fun h ↦ (hbranch h).elim
    push Not at hbranch; rw [hph1]; dsimp only
    have hstat : (B + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ s0 = -g := by
      rw [zero_smul, add_zero]; exact direct_mulVec_s0_eq_neg_grad hT hgInv g
    refine ⟨⟨le_rfl, hstat, hbranch.2, zero_mul _⟩, ?_⟩
    rw [zero_smul, add_zero]; exact (posDef_direct_of_posFactors hT hgInv).posSemidef

/-- When `cfg.nMax < n`, `T.IsUpperUnitriangular`, `∀ i, 0 < gInv i`, and `0 < Δ`,
`ldlTrPhaseOne` always returns a modified-shift KKT pair `(s⁺, σ⁺)` satisfying `IsModShiftKKT`. -/
theorem ldlTrPhaseOne_isModShiftKKT {cfg : LDLtrThresholds} (hn : cfg.nMax < n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperUnitriangular)
    {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i) (g : Fin n → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    let ph1 := ldlTrPhaseOne cfg T gInv g Δ
    IsModShiftKKT (Tᵀ)⁻¹ (fun i ↦ (gInv i)⁻¹) (diagGramDiag T) g Δ ph1.1 ph1.2 := by
  intro ph1
  have hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr hT.isUnit_det
  let s0 := -((T * Matrix.diagonal gInv * Tᵀ) *ᵥ g); let d := fun i ↦ (gInv i)⁻¹
  by_cases hbranch : (∃ i, gInv i ≤ 0) ∨ Δ < ‖WithLp.toLp 2 s0‖
  · have hcond : T.IsUpperUnitriangular ∧ 0 < Δ := ⟨hT, hΔ⟩
    have hph1 : ph1 =
        let hEx := exists_isModShiftKKT (L := (Tᵀ)⁻¹) (T := T)
          (by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
            Matrix.nonsing_inv_mul T hT.isUnit_det])
          d (fun i ↦ diagGramDiag_pos_of_isUnit hT_unit i) g hΔ
        (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx)) := by
      dsimp only [ph1, ldlTrPhaseOne]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hbranch).elim, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
      split_ifs; rfl
    rw [hph1]
    exact Classical.choose_spec (Classical.choose_spec (exists_isModShiftKKT (L := (Tᵀ)⁻¹) (T := T)
      (by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
        Matrix.nonsing_inv_mul T hT.isUnit_det])
      d (fun i ↦ diagGramDiag_pos_of_isUnit hT_unit i) g hΔ))
  · have hph1 : ph1 = (s0, 0) := by
      dsimp only [ph1, ldlTrPhaseOne]; exact ite_eq_right_iff.mpr fun h ↦ (hbranch h).elim
    push Not at hbranch; rw [hph1]; dsimp only
    have hstat : ((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ d i + 0 * diagGramDiag T i) * ((Tᵀ)⁻¹)ᵀ) *ᵥ
        s0 = -g := by
      simp only [zero_mul, add_zero, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
      exact direct_mulVec_s0_eq_neg_grad hT hgInv g
    exact (isModShiftKKT_iff _ _ _ _ _ _ _).mpr ⟨le_rfl, hbranch.2, hstat, zero_mul _, fun i ↦ by
      simp only [zero_mul, add_zero]; exact (inv_pos.mpr (hgInv i)).le⟩

/-- Trial step `s_k` selected in one `LDLtr` iteration from Phase 1 (`ldlTrPhaseOne`), Phase 2
shift backtracking (`backtrackShift`), and objective comparison `f (x_k + s⁺) < f (x_k + s_cg)`. -/
noncomputable def ldlTrTrialStep (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) : Fin n → ℝ :=
  let g := grad it.x; let d := fun i ↦ (it.gInv i)⁻¹
  let ph1 := ldlTrPhaseOne cfg it.T it.gInv g it.Δ
  let ph2 := backtrackShift f it.x it.T d g ph1.2 it.γ cfg.iAlg3Max
  if f (it.x + ph1.1) < f (it.x + ph2.1) then ph1.1 else ph2.1
theorem ldlTrTrialStep_def (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    ldlTrTrialStep cfg f grad it =
      let g := grad it.x; let d := fun i ↦ (it.gInv i)⁻¹
      let ph1 := ldlTrPhaseOne cfg it.T it.gInv g it.Δ
      let ph2 := backtrackShift f it.x it.T d g ph1.2 it.γ cfg.iAlg3Max
      if f (it.x + ph1.1) < f (it.x + ph2.1) then ph1.1 else ph2.1 := by rfl

/-- One outer iteration of `LDLtr`, combining `ldlTrPhaseOne`, `backtrackShift`, actual-to-model
ratio evaluation, iterate and `γ` updates, trust-region radius update, and curvature-guarded
two-stage `TGTᵀ` inverse BFGS factor updates. -/
noncomputable def ldlTrStep (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) : LDLtrIterate n :=
  let g := grad it.x; let d := fun i ↦ (it.gInv i)⁻¹
  let B := (it.Tᵀ)⁻¹ * Matrix.diagonal d * it.T⁻¹
  let ph1 := ldlTrPhaseOne cfg it.T it.gInv g it.Δ
  let s := ldlTrTrialStep cfg f grad it
  let pred := trPredDec B g s; let ρ := ldlTrRatio f B it.x g s
  let accept := 0 < pred ∧ cfg.c1 < ρ
  let x' := if accept then it.x + s else it.x
  let initImp := decide (f (it.x + shiftedStep it.T d g ph1.2) < f it.x)
  let bestIdx := (backtrackShift f it.x it.T d g ph1.2 it.γ cfg.iAlg3Max).2.2
  let γ' :=
    if accept then gammaUpdate it.γ cfg.γMin cfg.γMax initImp bestIdx cfg.iAlg3Max else it.γ
  let Δ' := if cfg.c2 < ρ then (if ‖WithLp.toLp 2 s‖ ≤ cfg.c3 * it.Δ then it.Δ else cfg.c4 * it.Δ)
    else if cfg.c5 ≤ ρ ∧ ρ ≤ cfg.c6 then it.Δ else cfg.c7 * it.Δ
  let tg' := if accept then safeTgtBfgsUpdate it.T it.gInv s (grad x' - g) else (it.T, it.gInv)
  { x := x', T := tg'.1, gInv := tg'.2, Δ := Δ', γ := γ', iter := it.iter + 1 }
theorem ldlTrStep_def (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    ldlTrStep cfg f grad it =
      let g := grad it.x; let d := fun i ↦ (it.gInv i)⁻¹
      let B := (it.Tᵀ)⁻¹ * Matrix.diagonal d * it.T⁻¹
      let ph1 := ldlTrPhaseOne cfg it.T it.gInv g it.Δ
      let s := ldlTrTrialStep cfg f grad it
      let pred := trPredDec B g s; let ρ := ldlTrRatio f B it.x g s
      let accept := 0 < pred ∧ cfg.c1 < ρ
      let x' := if accept then it.x + s else it.x
      let initImp := decide (f (it.x + shiftedStep it.T d g ph1.2) < f it.x)
      let bestIdx := (backtrackShift f it.x it.T d g ph1.2 it.γ cfg.iAlg3Max).2.2
      let γ' :=
        if accept then gammaUpdate it.γ cfg.γMin cfg.γMax initImp bestIdx cfg.iAlg3Max else it.γ
      let Δ' := if cfg.c2 < ρ then
          (if ‖WithLp.toLp 2 s‖ ≤ cfg.c3 * it.Δ then it.Δ else cfg.c4 * it.Δ)
        else if cfg.c5 ≤ ρ ∧ ρ ≤ cfg.c6 then it.Δ else cfg.c7 * it.Δ
      let tg' := if accept then safeTgtBfgsUpdate it.T it.gInv s (grad x' - g) else (it.T, it.gInv)
      { x := x', T := tg'.1, gInv := tg'.2, Δ := Δ', γ := γ', iter := it.iter + 1 } := by rfl

/-- Primal point update formula of `ldlTrStep` in terms of `ldlTrTrialStep`. -/
theorem ldlTrStep_x (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
    let s := ldlTrTrialStep cfg f grad it
    let pred := trPredDec B (grad it.x) s; let ρ := ldlTrRatio f B it.x (grad it.x) s
    (ldlTrStep cfg f grad it).x = if 0 < pred ∧ cfg.c1 < ρ then it.x + s else it.x := by rfl

/-- Adaptive shift-backtracking factor update formula of `ldlTrStep`. -/
theorem ldlTrStep_γ (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    let d := fun i ↦ (it.gInv i)⁻¹
    let B := (it.Tᵀ)⁻¹ * Matrix.diagonal d * it.T⁻¹
    let ph1 := ldlTrPhaseOne cfg it.T it.gInv (grad it.x) it.Δ
    let s := ldlTrTrialStep cfg f grad it
    let pred := trPredDec B (grad it.x) s; let ρ := ldlTrRatio f B it.x (grad it.x) s
    let initImp := decide (f (it.x + shiftedStep it.T d (grad it.x) ph1.2) < f it.x)
    let bestIdx := (backtrackShift f it.x it.T d (grad it.x) ph1.2 it.γ cfg.iAlg3Max).2.2
    (ldlTrStep cfg f grad it).γ =
      if 0 < pred ∧ cfg.c1 < ρ then
        gammaUpdate it.γ cfg.γMin cfg.γMax initImp bestIdx cfg.iAlg3Max
      else it.γ := by rfl

/-- Trust-region radius update formula of `ldlTrStep` in terms of `ldlTrTrialStep`. -/
theorem ldlTrStep_Δ (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
    let s := ldlTrTrialStep cfg f grad it; let ρ := ldlTrRatio f B it.x (grad it.x) s
    (ldlTrStep cfg f grad it).Δ =
      if cfg.c2 < ρ then (if ‖WithLp.toLp 2 s‖ ≤ cfg.c3 * it.Δ then it.Δ else cfg.c4 * it.Δ)
      else if cfg.c5 ≤ ρ ∧ ρ ≤ cfg.c6 then it.Δ else cfg.c7 * it.Δ := by rfl

/-- Factor pair `(T, gInv)` update formula of `ldlTrStep` in terms of `ldlTrTrialStep`. -/
theorem ldlTrStep_factors (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
    let s := ldlTrTrialStep cfg f grad it
    let pred := trPredDec B (grad it.x) s; let ρ := ldlTrRatio f B it.x (grad it.x) s
    ((ldlTrStep cfg f grad it).T, (ldlTrStep cfg f grad it).gInv) =
      if 0 < pred ∧ cfg.c1 < ρ then
        safeTgtBfgsUpdate it.T it.gInv s (grad (it.x + s) - grad it.x)
      else (it.T, it.gInv) := by dsimp only [ldlTrStep]; split_ifs <;> simp

/-- Outer iteration counter increment of `ldlTrStep`. -/
@[simp, grind =]
theorem ldlTrStep_iter (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    (ldlTrStep cfg f grad it).iter = it.iter + 1 := by rfl

private lemma mulVec_inj_of_posDef_add_smul_one {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {σ : ℝ} (hσ : 0 ≤ σ) {u v : Fin n → ℝ}
    (huv : (B + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u =
      (B + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) : u = v := by
  by_contra hne
  have hzero : (B + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hBpos : 0 < dotProduct (u - v) (B *ᵥ (u - v)) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hInonneg : 0 ≤ σ * dotProduct (u - v) (u - v) :=
    mul_nonneg hσ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have htot : dotProduct (u - v)
      ((B + σ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (u - v)) = 0 := by rw [hzero, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at htot; linarith

/-- When `n ≤ cfg.nMax`, `cfg.iAlg3Max = 0`, and `it.HasPosFactors cfg`, the Phase 2 zero-budget
shifted solve coincides uniquely with the Phase 1 Moré–Sorensen step, so `ldlTrTrialStep` equals
`(ldlTrPhaseOne cfg it.T it.gInv (grad it.x) it.Δ).1`. -/
theorem ldlTrStep_eq_phaseOne_of_smallDim_zero_iAlg3 {cfg : LDLtrThresholds}
    (hn : n ≤ cfg.nMax) (hi3 : cfg.iAlg3Max = 0) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) {it : LDLtrIterate n} (hit : it.HasPosFactors cfg) :
    ldlTrTrialStep cfg f grad it =
      (ldlTrPhaseOne cfg it.T it.gInv (grad it.x) it.Δ).1 := by
  rcases hit with ⟨hT, hgInv, hΔ, -, -⟩
  set g := grad it.x; set d := fun i ↦ (it.gInv i)⁻¹
  set B := (it.Tᵀ)⁻¹ * Matrix.diagonal d * it.T⁻¹
  set ph1 := ldlTrPhaseOne cfg it.T it.gInv g it.Δ
  obtain ⟨hKKT, -⟩ := ldlTrPhaseOne_isTrBallKKT hn hT hgInv g hΔ
  have hLT : ((it.Tᵀ)⁻¹)ᵀ * it.T = 1 := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_mul it.T hT.isUnit_det]
  have hsol_cg : (B + ph1.2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      shiftedStep it.T d g ph1.2 = -g := by
    have hs := shiftedStep_solves hLT (fun i ↦ inv_pos.mpr (hgInv i)) hKKT.lam_nonneg g
    rwa [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose] at hs
  have hcg_eq : shiftedStep it.T d g ph1.2 = ph1.1 :=
    mulVec_inj_of_posDef_add_smul_one (posDef_direct_of_posFactors hT hgInv) hKKT.lam_nonneg
      (hsol_cg.trans hKKT.stationarity.symm)
  rw [ldlTrTrialStep_def]; dsimp only
  rw [hi3, backtrackShift_zero_iMax]; dsimp only; rw [hcg_eq, ite_id]

/-- `k`-step iteration of `ldlTrStep`. -/
noncomputable def ldlTrIter (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) : ℕ → LDLtrIterate n
  | 0 => it
  | k + 1 => ldlTrStep cfg f grad (ldlTrIter cfg f grad it k)

@[simp, grind =] theorem ldlTrIter_zero (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) : ldlTrIter cfg f grad it 0 = it := by
  rfl

theorem ldlTrIter_succ (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) (k : ℕ) :
    ldlTrIter cfg f grad it (k + 1) = ldlTrStep cfg f grad (ldlTrIter cfg f grad it k) := by rfl

/-- `ldlTrStep` preserves `LDLtrIterate.HasPosFactors`. -/
theorem hasPosFactors_ldlTrStep (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) {it : LDLtrIterate n} (hit : it.HasPosFactors cfg) :
    (ldlTrStep cfg f grad it).HasPosFactors cfg := by
  rcases hit with ⟨hT, hg, hΔ, hγ_lo, hγ_hi⟩
  have hγ_minmax : cfg.γMin ≤ cfg.γMax := le_trans cfg.hγ0_lo cfg.hγ0_hi
  rw [LDLtrIterate.hasPosFactors_iff, ldlTrStep_def]; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> [exact (safeTgtBfgsUpdate_spec hT hg _ _).1; exact hT]
  · split_ifs <;> [exact (safeTgtBfgsUpdate_spec hT hg _ _).2.1; exact hg]
  · split_ifs <;> [exact hΔ; exact mul_pos (lt_trans zero_lt_one cfg.hc4) hΔ; exact hΔ;
      exact mul_pos cfg.hc7 hΔ]
  · split_ifs <;> [exact (gammaUpdate_mem_Icc _ hγ_minmax _ _ _).1; exact hγ_lo]
  · split_ifs <;> [exact (gammaUpdate_mem_Icc _ hγ_minmax _ _ _).2; exact hγ_hi]

/-- `ldlTrIter` preserves `LDLtrIterate.HasPosFactors` at every outer iteration `k`. -/
theorem hasPosFactors_ldlTrIter (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) {it : LDLtrIterate n} (hit : it.HasPosFactors cfg)
    (k : ℕ) : (ldlTrIter cfg f grad it k).HasPosFactors cfg := by
  induction k with
  | zero => exact hit
  | succ _ ih => exact hasPosFactors_ldlTrStep cfg f grad ih

/-- Each `ldlTrStep` does not increase the objective value `f`. -/
theorem ldlTrStep_nonincreasing (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    f (ldlTrStep cfg f grad it).x ≤ f it.x := by
  rw [ldlTrStep_x]; split_ifs with hacc
  · rcases hacc with ⟨hpred, hρ⟩
    have hρ_pos : 0 < ldlTrRatio f _ it.x (grad it.x) _ := lt_trans cfg.hc1 hρ
    rw [ldlTrRatio_def, lt_div_iff₀ hpred, zero_mul, sub_pos] at hρ_pos
    exact hρ_pos.le
  · exact le_rfl

/-- Objective values along `ldlTrIter` form an antitone sequence. -/
theorem ldlTrIter_antitone (cfg : LDLtrThresholds) (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) (it : LDLtrIterate n) :
    Antitone (fun k ↦ f (ldlTrIter cfg f grad it k).x) :=
  antitone_nat_of_succ_le fun k ↦ ldlTrStep_nonincreasing cfg f grad (ldlTrIter cfg f grad it k)

end LDLtrIteration

end Papers.arxiv_2312_06884

end
