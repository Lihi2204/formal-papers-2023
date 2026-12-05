module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v1),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03307.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Literal Source-Statement Counterexamples for Parallel MWU

This module formalizes three concrete, genuine-carrier counterexamples under standard Lean axioms
documenting literal source discrepancies in `arXiv:2307.03307v1` (Ju, Yesil, Sun, Chekuri, and
Solomonik):

1. **`literalMwu_false_infeasible_counterexample`** (`sample-authordraft.tex:705-709`, `1250-1254`):
   Without rescaling `P` by `(1 + ε / 3)⁻¹`, a feasible `1 × 1` mixed LP `(![![1]], ![![1]])` has
   initial gradients `g = ![1]` and `h = ![1]`, producing a zero direction `d = ![0]` at
   `x₀ = mwuInit ε P` (triggering false infeasibility), whereas the scaled packing matrix
   `P' = mwuScaledPacking ε P` yields `0 < d' 0` at `mwuInit (mwuInternalEps ε) P'`.
2. **`literalMwu_init_potential_gt_eps_counterexample`** (`sample-authordraft.tex:697-698`, `1240`):
   With unscaled tolerance `ε` instead of `mwuInternalEps ε = ε / 4`, a feasible `2 × 12` mixed LP
   has exact initial potential `mwuPotentialOn Finset.univ (mwuEta (2 + 2) ε) P C (mwuInit ε P) =
   (61 / 60) * ε > ε` for every `0 < ε ≤ 1`.
3. **`literalBinSearch_earlyReturn_overshoots_counterexample`**
   (`sample-authordraft.tex:1485-1487`):
   In Algorithm 3, returning raw `α = 2 ^ p` upon reaching
   `1 ≤ min(z + 2 ^ p * dz)` and `1 ≤ bangForBuckOn ... (2 ^ p)` overshoots the packing constraint
   `1 + ε` on a feasible `1 × 2` mixed LP at `p = 16`, whereas `repairedStepSize` equals
   `coverTruncStep`, attaining `(C *ᵥ (x₀ + α_rep • d)) 0 = 1` and
   `(P *ᵥ (x₀ + α_rep • d)) 0 = 129 / 150 ≤ 1`.

## Main declarations

- `Papers.arxiv_2307_03307.literalMwu_false_infeasible_counterexample`
- `Papers.arxiv_2307_03307.literalMwu_init_potential_gt_eps_counterexample`
- `Papers.arxiv_2307_03307.literalBinSearch_earlyReturn_overshoots_counterexample`

## Source correspondence

- `sample-authordraft.tex:705-709` and `1250-1254`:
  `literalMwu_false_infeasible_counterexample`.
- `sample-authordraft.tex:697-698` and `1240`:
  `literalMwu_init_potential_gt_eps_counterexample`.
- `sample-authordraft.tex:1485-1487`:
  `literalBinSearch_earlyReturn_overshoots_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full discussion of all three literal source
discrepancies (`L705-709`/`L1250-1254`, `L697-698`/`L1240`, and `L1485-1487`).
-/

public section

namespace Papers.arxiv_2307_03307

open scoped BigOperators Matrix

/-- Counterexample to the literal unscaled MWU initialization and step in Algorithms 1 and 2
(`sample-authordraft.tex:705-709`, `1250-1254`): on the feasible `1 × 1` mixed LP
`P = ![![1]]`, `C = ![![1]]` with `xStar = ![1]` and `ε = 1 / 10`, unscaled `mwuInit ε P` gives
`(C *ᵥ x₀) 0 < 1`, `g = ![1]`, `h = ![1]`, and `mwuDirection η g h x₀ = ![0]`, whereas with
`P' = mwuScaledPacking ε P` and `x₀' = mwuInit (mwuInternalEps ε) P'`, `0 < d' 0`. -/
theorem literalMwu_false_infeasible_counterexample :
    let ε : ℝ := 1 / 10
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let xStar : Fin 1 → ℝ := ![1]
    let S : Finset (Fin 1) := Finset.univ
    (∀ j i, 0 ≤ P j i) ∧ (∀ i, ∃ j, 0 < P j i) ∧ (∀ k i, 0 ≤ C k i) ∧
    IsMixedPCFeasible P C xStar ∧
    (let x₀ := mwuInit ε P
     let η := mwuEta 2 ε
     let g := packingGrad η P (P *ᵥ x₀)
     let h := coveringGradOn S η C (C *ᵥ x₀)
     (C *ᵥ x₀) 0 < 1 ∧ g = ![1] ∧ h = ![1] ∧ mwuDirection η g h x₀ = ![0]) ∧
    (let P' := mwuScaledPacking ε P
     let ε' := mwuInternalEps ε
     let x₀' := mwuInit ε' P'
     let η' := mwuEta 2 ε'
     let g' := packingGrad η' P' (P' *ᵥ x₀')
     let h' := coveringGradOn S η' C (C *ᵥ x₀')
     0 < mwuDirection η' g' h' x₀' 0) := by
  dsimp only
  set ε : ℝ := 1 / 10
  let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let xStar : Fin 1 → ℝ := ![1]
  let S : Finset (Fin 1) := Finset.univ
  have hP_nn : ∀ j i, 0 ≤ P j i := fun j i ↦ by fin_cases j; fin_cases i; norm_num [P]
  have hP_col : ∀ i, ∃ j, 0 < P j i := fun i ↦ ⟨0, by fin_cases i; norm_num [P]⟩
  have hC_nn : ∀ k i, 0 ≤ C k i := fun k i ↦ by fin_cases k; fin_cases i; norm_num [C]
  have hfeas : IsMixedPCFeasible P C xStar := by
    rw [isMixedPCFeasible_iff]
    exact ⟨fun i ↦ by fin_cases i; norm_num [xStar],
      fun j ↦ by fin_cases j; simp [P, xStar, Matrix.mulVec, dotProduct],
      fun k ↦ by fin_cases k; simp [C, xStar, Matrix.mulVec, dotProduct]⟩
  have hcolP : colInfNorm P 0 = 1 := by
    rw [colInfNorm_def]
    simp only [Finset.univ_nonempty, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j; norm_num [P]) ?_
    exact (by norm_num [P] : (1 : ℝ) ≤ |P 0 0|).trans
      (Finset.le_sup' (fun r ↦ |P r 0|) (Finset.mem_univ 0))
  set x₀ := mwuInit ε P
  set η := mwuEta 2 ε
  set g := packingGrad η P (P *ᵥ x₀)
  set h := coveringGradOn S η C (C *ᵥ x₀)
  have hx₀ : x₀ = ![1 / 10] := by
    ext i
    fin_cases i
    simp [x₀, mwuInit_apply, hcolP, ε]
  have hCx₀ : (C *ᵥ x₀) 0 < 1 := by
    simp [C, hx₀, Matrix.mulVec, dotProduct]
    norm_num
  have hgsmax : gradSmax η (P *ᵥ x₀) 0 = 1 := by
    simp
  have hgsmin : S.softmax (fun r ↦ -(η * (C *ᵥ x₀) r)) 0 = 1 := by
    simp [S]
  have hg : g = ![1] := by
    ext i
    fin_cases i
    rw [show g = packingGrad η P (P *ᵥ x₀) from rfl, packingGrad_apply, Fin.sum_univ_one, hgsmax]
    simp [P]
  have hh : h = ![1] := by
    ext i
    fin_cases i
    rw [show h = coveringGradOn S η C (C *ᵥ x₀) from rfl, coveringGradOn_apply,
      show S = Finset.univ from rfl, Fin.sum_univ_one, hgsmin]
    simp [C]
  have hd : mwuDirection η g h x₀ = ![0] := by
    ext i
    fin_cases i
    rw [mwuDirection_apply, hg, hh]
    simp
  set P' := mwuScaledPacking ε P
  set ε' := mwuInternalEps ε
  set x₀' := mwuInit ε' P'
  set η' := mwuEta 2 ε'
  set g' := packingGrad η' P' (P' *ᵥ x₀')
  set h' := coveringGradOn S η' C (C *ᵥ x₀')
  have hP'00 : P' 0 0 = 30 / 31 := by
    rw [show P' = mwuScaledPacking ε P from rfl, mwuScaledPacking_def, mwuDelta_def]
    simp [P, ε]
    norm_num
  have hP'_col : ∀ i : Fin 1, ∃ j : Fin 1, 0 < P' j i := fun i ↦
    ⟨0, by rw [Fin.eq_zero i, hP'00]; norm_num⟩
  have hε'_pos : 0 < ε' := by
    rw [show ε' = mwuInternalEps ε from rfl, mwuInternalEps_def]
    norm_num [ε]
  have hx₀'_pos : 0 < x₀' 0 := mwuInit_pos hε'_pos hP'_col 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη'_pos : 0 < η' := by
    rw [show η' = mwuEta 2 ε' from rfl, mwuEta_def]
    positivity
  have hgsmax' : gradSmax η' (P' *ᵥ x₀') 0 = 1 := by
    simp
  have hgsmin' : S.softmax (fun r ↦ -(η' * (C *ᵥ x₀') r)) 0 = 1 := by
    simp [S]
  have hg'0 : g' 0 = 30 / 31 := by
    rw [show g' = packingGrad η' P' (P' *ᵥ x₀') from rfl, packingGrad_apply, Fin.sum_univ_one,
      hgsmax', hP'00, mul_one]
  have hh'0 : h' 0 = 1 := by
    rw [show h' = coveringGradOn S η' C (C *ᵥ x₀') from rfl, coveringGradOn_apply,
      show S = Finset.univ from rfl, Fin.sum_univ_one, hgsmin']
    simp [C]
  have hgam'0 : 0 < mwuGamma g' h' 0 := by
    rw [mwuGamma_of_pos (by rw [hh'0]; norm_num), hg'0, hh'0]
    norm_num
  have hd'0 : 0 < mwuDirection η' g' h' x₀' 0 := by
    rw [mwuDirection_apply]
    exact mul_pos (mul_pos (by positivity) hgam'0) hx₀'_pos
  exact ⟨hP_nn, hP_col, hC_nn, hfeas, ⟨hCx₀, hg, hh, hd⟩, hd'0⟩

/-- Counterexample to the literal unscaled initial-potential bound
(`sample-authordraft.tex:697-698`, `1240`): on the feasible `2 × 12` mixed LP `P j i = 1`,
`C k i = if i = 11 then 1 else 0`, `xStar i = if i = 11 then 1 else 0`, for every `0 < ε ≤ 1`,
using unscaled `ε` in `mwuInit ε P` and `mwuEta (2 + 2) ε` gives `(C *ᵥ mwuInit ε P) k < 1` and
exact initial potential
`mwuPotentialOn Finset.univ (mwuEta (2 + 2) ε) P C (mwuInit ε P) = (61 / 60) * ε > ε`. -/
theorem literalMwu_init_potential_gt_eps_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let P : Matrix (Fin 2) (Fin 12) ℝ := Matrix.of fun _ _ ↦ 1
    let C : Matrix (Fin 2) (Fin 12) ℝ := Matrix.of fun _ i ↦ if i = 11 then 1 else 0
    let xStar : Fin 12 → ℝ := fun i ↦ if i = 11 then 1 else 0
    (∀ j i, 0 ≤ P j i) ∧ (∀ i, ∃ j, 0 < P j i) ∧ (∀ k i, 0 ≤ C k i) ∧
    IsMixedPCFeasible P C xStar ∧
    (∀ k, (C *ᵥ mwuInit ε P) k < 1) ∧
    mwuPotentialOn Finset.univ (mwuEta (2 + 2) ε) P C (mwuInit ε P) = (61 / 60) * ε ∧
    ε < mwuPotentialOn Finset.univ (mwuEta (2 + 2) ε) P C (mwuInit ε P) := by
  dsimp only
  let P : Matrix (Fin 2) (Fin 12) ℝ := Matrix.of fun _ _ ↦ 1
  let C : Matrix (Fin 2) (Fin 12) ℝ := Matrix.of fun _ i ↦ if i = 11 then 1 else 0
  let xStar : Fin 12 → ℝ := fun i ↦ if i = 11 then 1 else 0
  have hP_nn : ∀ j i, 0 ≤ P j i := fun _ _ ↦ by norm_num [P]
  have hP_col : ∀ i, ∃ j, 0 < P j i := fun _ ↦ ⟨0, by norm_num [P]⟩
  have hC_nn : ∀ k i, 0 ≤ C k i := fun _ i ↦ by
    dsimp [C]
    split_ifs <;> norm_num
  have hfeas : IsMixedPCFeasible P C xStar := by
    rw [isMixedPCFeasible_iff]
    refine ⟨fun i ↦ by dsimp [xStar]; split_ifs <;> norm_num, fun j ↦ ?_, fun k ↦ ?_⟩
    · simp [P, xStar, Matrix.mulVec, dotProduct]
    · simp only [C, xStar, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hsq : (∑ i : Fin 12,
          (if i = (11 : Fin 12) then (1 : ℝ) else 0) *
            (if i = (11 : Fin 12) then (1 : ℝ) else 0)) =
          ∑ i : Fin 12, if i = (11 : Fin 12) then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> norm_num
      rw [hsq, Finset.sum_ite_eq']
      simp
  have hcolP : ∀ i : Fin 12, colInfNorm P i = 1 := fun i ↦ by
    rw [colInfNorm_def]
    simp only [Finset.univ_nonempty, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by norm_num [P]) ?_
    exact (by norm_num [P] : (1 : ℝ) ≤ |P 0 i|).trans
      (Finset.le_sup' (fun r ↦ |P r i|) (Finset.mem_univ 0))
  have hx₀ : mwuInit ε P = fun _ ↦ ε / 12 := by
    ext i
    rw [mwuInit_apply, hcolP i]
    norm_num
  have hPx₀ : P *ᵥ mwuInit ε P = fun _ ↦ ε := by
    ext j
    rw [hx₀, Matrix.mulVec, dotProduct]
    simp only [P, Matrix.of_apply, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hCx₀ : C *ᵥ mwuInit ε P = fun _ ↦ ε / 12 := by
    ext k
    rw [hx₀, Matrix.mulVec, dotProduct]
    simp only [C, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hCx₀_lt : ∀ k, (C *ᵥ mwuInit ε P) k < 1 := fun k ↦ by
    rw [hCx₀]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : mwuEta (2 + 2) ε = 20 * Real.log 2 / ε := by
    rw [mwuEta_def]
    have h4 : Real.log ((2 + 2 : ℕ) : ℝ) = 2 * Real.log 2 := by
      rw [show ((2 + 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h4]
    ring
  have hη_pos : 0 < mwuEta (2 + 2) ε := by
    rw [hη]
    positivity
  have hsmax : smax (mwuEta (2 + 2) ε) (P *ᵥ mwuInit ε P) = ε + ε / 20 := by
    rw [smax_def, smaxOn_def, hPx₀,
      Finset.logSumExp_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty),
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, add_div,
      mul_div_cancel_left₀ _ hη_pos.ne', hη]
    field_simp [hlog2_pos.ne', hε0.ne']
  have hsmin : sminOn Finset.univ (mwuEta (2 + 2) ε) (C *ᵥ mwuInit ε P) = ε / 12 - ε / 20 := by
    rw [sminOn_eq_neg_logSumExp_div, hCx₀,
      Finset.logSumExp_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty),
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, neg_add, add_div, neg_neg,
      mul_div_cancel_left₀ _ hη_pos.ne', hη]
    field_simp [hlog2_pos.ne', hε0.ne']
    ring
  have hpot : mwuPotentialOn Finset.univ (mwuEta (2 + 2) ε) P C (mwuInit ε P) = (61 / 60) * ε := by
    rw [mwuPotentialOn_def, hsmax, hsmin]
    ring
  exact ⟨hP_nn, hP_col, hC_nn, hfeas, hCx₀_lt, hpot, by linarith⟩

/-- Counterexample to the literal early-return line `line:early_stop_bin` in Algorithm 3
(`sample-authordraft.tex:1485-1487`): on the feasible `1 × 2` mixed LP `P = Matrix.of ![![1, 1]]`,
`C = Matrix.of ![![6 / 5, 0]]` with `xStar = ![5 / 6, 0]` and `ε = 1 / 5`, starting from
`x₀ = mwuInit (mwuInternalEps ε) (mwuScaledPacking ε P)`, exponential search does not terminate
for `q < 16` (`1 ≤ bangForBuckOn ... (2 ^ q)` and `(C *ᵥ (x₀ + 2 ^ q • d)) 0 < 1`), triggers
early stopping at `p = 16` (`α = 2 ^ 16`) where `1 ≤ bangForBuckOn ... α` and
`1 ≤ (C *ᵥ (x₀ + α • d)) 0`, yet overshoots the packing tolerance `1 + ε < (P *ᵥ (x₀ + α • d)) 0`,
whereas `repairedStepSize` equals `coverTruncStep`, giving `(C *ᵥ (x₀ + α_rep • d)) 0 = 1` and
`(P *ᵥ (x₀ + α_rep • d)) 0 = 129 / 150 ≤ 1`. -/
theorem literalBinSearch_earlyReturn_overshoots_counterexample :
    let ε : ℝ := 1 / 5
    let P : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![6 / 5, 0]]
    let xStar : Fin 2 → ℝ := ![5 / 6, 0]
    let S : Finset (Fin 1) := Finset.univ
    let P' := mwuScaledPacking ε P
    let ε' := mwuInternalEps ε
    let η := mwuEta 2 ε'
    let x₀ := mwuInit ε' P'
    let d := mwuDirection η (packingGrad η P' (P' *ᵥ x₀)) (coveringGradOn S η C (C *ᵥ x₀)) x₀
    let f := bangForBuckOn S η (P' *ᵥ x₀) (P' *ᵥ d) (C *ᵥ x₀) (C *ᵥ d)
    (∀ j i, 0 ≤ P j i) ∧ (∀ i, ∃ j, 0 < P j i) ∧ (∀ k i, 0 ≤ C k i) ∧
    IsMixedPCFeasible P C xStar ∧
    (∀ q < 16, 1 ≤ f ((2 : ℝ) ^ q) ∧ (C *ᵥ (x₀ + (2 : ℝ) ^ q • d)) 0 < 1) ∧
    1 ≤ f ((2 : ℝ) ^ 16) ∧ 1 ≤ (C *ᵥ (x₀ + (2 : ℝ) ^ 16 • d)) 0 ∧
    1 + ε < (P *ᵥ (x₀ + (2 : ℝ) ^ 16 • d)) 0 ∧
    (let α_rep := repairedStepSize S η (P' *ᵥ x₀) (P' *ᵥ d) (C *ᵥ x₀) (C *ᵥ d) ε'
     α_rep = coverTruncStep S (C *ᵥ x₀) (C *ᵥ d) ∧
     (C *ᵥ (x₀ + α_rep • d)) 0 = 1 ∧
     (P *ᵥ (x₀ + α_rep • d)) 0 = 129 / 150 ∧
     (P *ᵥ (x₀ + α_rep • d)) 0 ≤ 1 ∧
     (P *ᵥ (x₀ + α_rep • d)) 0 ≤ 1 + ε) := by
  dsimp only
  set ε : ℝ := 1 / 5
  let P : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1]]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![6 / 5, 0]]
  let xStar : Fin 2 → ℝ := ![5 / 6, 0]
  let S : Finset (Fin 1) := Finset.univ
  set P' := mwuScaledPacking ε P
  set ε' := mwuInternalEps ε
  set η := mwuEta 2 ε'
  set x₀ := mwuInit ε' P'
  set g := packingGrad η P' (P' *ᵥ x₀)
  set h := coveringGradOn S η C (C *ᵥ x₀)
  set d := mwuDirection η g h x₀
  set f := bangForBuckOn S η (P' *ᵥ x₀) (P' *ᵥ d) (C *ᵥ x₀) (C *ᵥ d)
  have hP_nn : ∀ j i, 0 ≤ P j i := fun j i ↦ by fin_cases j; fin_cases i <;> norm_num [P]
  have hP_col : ∀ i, ∃ j, 0 < P j i := fun i ↦ ⟨0, by fin_cases i <;> norm_num [P]⟩
  have hC_nn : ∀ k i, 0 ≤ C k i := fun k i ↦ by fin_cases k; fin_cases i <;> norm_num [C]
  have hfeas : IsMixedPCFeasible P C xStar := by
    rw [isMixedPCFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xStar], fun j ↦ ?_, fun k ↦ ?_⟩
    · fin_cases j
      simp [P, xStar, Matrix.mulVec, dotProduct]
      norm_num
    · fin_cases k
      simp [C, xStar, Matrix.mulVec, dotProduct]
  have hP' : ∀ j i, P' j i = 15 / 16 := fun j i ↦ by
    fin_cases j
    fin_cases i <;>
      rw [show P' = mwuScaledPacking ε P from rfl, mwuScaledPacking_def, mwuDelta_def] <;>
      simp [P, ε] <;> norm_num
  have hU1_univ : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext k
    fin_cases k
    simp
  have hcolP' : ∀ i : Fin 2, colInfNorm P' i = 15 / 16 := fun i ↦ by
    rw [colInfNorm_def]
    simp only [Finset.univ_nonempty, ↓reduceDIte]
    refine le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by rw [Fin.eq_zero j, hP']; norm_num) ?_
    exact (by rw [hP']; norm_num : (15 / 16 : ℝ) ≤ |P' 0 i|).trans
      (Finset.le_sup' (fun r ↦ |P' r i|) (Finset.mem_univ 0))
  have hε'_eq : ε' = 1 / 20 := by
    rw [show ε' = mwuInternalEps ε from rfl, mwuInternalEps_def]
    norm_num [ε]
  have hx₀ : x₀ = ![2 / 75, 2 / 75] := by
    ext i
    fin_cases i <;> simp [x₀, mwuInit_apply, hcolP', hε'_eq] <;> norm_num
  have hPx₀_eq : (P *ᵥ x₀) 0 = 4 / 75 := by
    simp [P, hx₀, Matrix.mulVec, dotProduct]
    norm_num
  have hP'x₀_eq : (P' *ᵥ x₀) 0 = 1 / 20 := by
    simp [Matrix.mulVec, dotProduct, hx₀, hP']
    norm_num
  have hCx₀_eq : (C *ᵥ x₀) 0 = 4 / 125 := by
    simp [C, hx₀, Matrix.mulVec, dotProduct]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη_eq : η = 200 * Real.log 2 := by
    rw [show η = mwuEta 2 ε' from rfl, mwuEta_def, hε'_eq]
    ring
  have hη_pos : 0 < η := by
    rw [hη_eq]
    positivity
  have hgsmax : gradSmax η (P' *ᵥ x₀) 0 = 1 := by
    simp
  have hgsmin : S.softmax (fun r ↦ -(η * (C *ᵥ x₀) r)) 0 = 1 := by
    simp [S]
  have hg : g = ![15 / 16, 15 / 16] := by
    ext i
    rw [show g = packingGrad η P' (P' *ᵥ x₀) from rfl, packingGrad_apply, Fin.sum_univ_one,
      hgsmax, hP', mul_one]
    fin_cases i <;> simp
  have hh : h = ![6 / 5, 0] := by
    ext i
    rw [show h = coveringGradOn S η C (C *ᵥ x₀) from rfl, coveringGradOn_apply,
      show S = Finset.univ from rfl, Fin.sum_univ_one, hgsmin]
    fin_cases i <;> simp [C]
  have hgam0 : mwuGamma g h 0 = 7 / 32 := by
    rw [mwuGamma_of_pos (by rw [hh]; norm_num), hg, hh]
    norm_num
  have hgam1 : mwuGamma g h 1 = 0 := by
    rw [mwuGamma_of_nonpos (by rw [hh]; norm_num)]
  have hd0 : d 0 = 7 / (480000 * Real.log 2) := by
    rw [show d = mwuDirection η g h x₀ from rfl, mwuDirection_apply, hx₀, hgam0, hη_eq]
    simp only [Matrix.cons_val_zero]
    field_simp [hlog2_pos.ne']
    ring
  have hd1 : d 1 = 0 := by
    rw [show d = mwuDirection η g h x₀ from rfl, mwuDirection_apply, hgam1]
    ring
  have hPd0 : (P *ᵥ d) 0 = 7 / (480000 * Real.log 2) := by
    simp [P, Matrix.mulVec, dotProduct, hd0, hd1]
  have hP'd0 : (P' *ᵥ d) 0 = 7 / (512000 * Real.log 2) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP', hP', hd0, hd1]
    field_simp [hlog2_pos.ne']
    ring
  have hCd0 : (C *ᵥ d) 0 = 7 / (400000 * Real.log 2) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [C, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hd0, hd1, mul_zero, add_zero]
    field_simp [hlog2_pos.ne']
    ring
  have hbfb_const : ∀ {α : ℝ}, 0 < α → f α = 32 / 25 := fun {α} hα ↦ by
    rw [show f = bangForBuckOn S η (P' *ᵥ x₀) (P' *ᵥ d) (C *ᵥ x₀) (C *ᵥ d) from rfl,
      bangForBuckOn_def, lineSearchPhiOn_def, lineSearchPsi_def, smax_def, smax_def, hU1_univ,
      show S = {0} from hU1_univ,
      smaxOn_singleton 0 hη_pos.ne', smaxOn_singleton 0 hη_pos.ne',
      sminOn_singleton 0 hη_pos.ne', sminOn_singleton 0 hη_pos.ne']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [hP'd0, hCd0]
    field_simp [hα.ne', hlog2_pos.ne']
    norm_num
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have hlt := Real.log_two_gt_d9
    linarith
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by
    have hlt := Real.log_two_lt_d9
    linarith
  have hq_lt16 : ∀ q < 16, 1 ≤ f ((2 : ℝ) ^ q) ∧ (C *ᵥ (x₀ + (2 : ℝ) ^ q • d)) 0 < 1 := by
    intro q hq
    refine ⟨by rw [hbfb_const (by positivity)]; norm_num, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hCx₀_eq, hCd0]
    have hpow_le : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ 15 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hCd_lt : 7 / (400000 * Real.log 2) < 7 / (400000 * (69 / 100)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have hmul_lt : (2 : ℝ) ^ q * (7 / (400000 * Real.log 2)) <
        (2 : ℝ) ^ 15 * (7 / (400000 * (69 / 100))) := by
      have h1 : (2 : ℝ) ^ q * (7 / (400000 * Real.log 2)) ≤
          (2 : ℝ) ^ 15 * (7 / (400000 * Real.log 2)) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
      have h2 : (2 : ℝ) ^ 15 * (7 / (400000 * Real.log 2)) <
          (2 : ℝ) ^ 15 * (7 / (400000 * (69 / 100))) :=
        mul_lt_mul_of_pos_left hCd_lt (by positivity)
      exact h1.trans_lt h2
    linarith [show (4 / 125 : ℝ) + (2 : ℝ) ^ 15 * (7 / (400000 * (69 / 100))) < 1 by norm_num]
  have hf16 : 1 ≤ f ((2 : ℝ) ^ 16) := by
    rw [hbfb_const (by positivity)]
    norm_num
  have hcov16 : 1 ≤ (C *ᵥ (x₀ + (2 : ℝ) ^ 16 • d)) 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hCx₀_eq, hCd0]
    have hCd_gt : 7 / (400000 * (7 / 10)) < 7 / (400000 * Real.log 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have hmul_gt : (2 : ℝ) ^ 16 * (7 / (400000 * (7 / 10))) <
        (2 : ℝ) ^ 16 * (7 / (400000 * Real.log 2)) :=
      mul_lt_mul_of_pos_left hCd_gt (by positivity)
    linarith [show (1 : ℝ) ≤ 4 / 125 + (2 : ℝ) ^ 16 * (7 / (400000 * (7 / 10))) by norm_num]
  have hover16 : 1 + ε < (P *ᵥ (x₀ + (2 : ℝ) ^ 16 • d)) 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hPx₀_eq, hPd0]
    have hPd_gt : 7 / (480000 * (7 / 10)) < 7 / (480000 * Real.log 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have hmul_gt : (2 : ℝ) ^ 16 * (7 / (480000 * (7 / 10))) <
        (2 : ℝ) ^ 16 * (7 / (480000 * Real.log 2)) :=
      mul_lt_mul_of_pos_left hPd_gt (by positivity)
    linarith [show (1 : ℝ) + ε < 4 / 75 + (2 : ℝ) ^ 16 * (7 / (480000 * (7 / 10))) by
      norm_num [ε]]
  set α_rep := repairedStepSize S η (P' *ᵥ x₀) (P' *ᵥ d) (C *ᵥ x₀) (C *ᵥ d) ε'
  have hS : S.Nonempty := Finset.univ_nonempty
  have hinf_eq : ∀ φ : Fin 1 → ℝ, S.inf' hS φ = φ 0 := fun φ ↦
    le_antisymm (S.inf'_le φ (Finset.mem_univ 0))
      (S.le_inf' hS φ fun k _ ↦ by rw [Fin.eq_zero k])
  have hsup_eq : ∀ φ : Fin 1 → ℝ, S.sup' hS φ = φ 0 := fun φ ↦
    le_antisymm (S.sup'_le hS φ fun k _ ↦ by rw [Fin.eq_zero k])
      (S.le_sup' φ (Finset.mem_univ 0))
  have hdy_nn : ∀ j, 0 ≤ (P' *ᵥ d) j := fun j ↦ by
    rw [Fin.eq_zero j, hP'd0]
    positivity
  have hdy_pos : ∃ j, 0 < (P' *ᵥ d) j := ⟨0, by rw [hP'd0]; positivity⟩
  have hz_lt : ∀ k ∈ S, (C *ᵥ x₀) k < 1 := fun k _ ↦ by
    rw [Fin.eq_zero k, hCx₀_eq]
    norm_num
  have hdz_nn : ∀ k ∈ S, 0 ≤ (C *ᵥ d) k := fun k _ ↦ by
    rw [Fin.eq_zero k, hCd0]
    positivity
  have hε'_pos : 0 < ε' := by rw [hε'_eq]; norm_num
  have hf1 : 1 ≤ bangForBuckOn S η (P' *ᵥ x₀) (P' *ᵥ d) (C *ᵥ x₀) (C *ᵥ d) 1 := by
    change 1 ≤ f 1
    rw [hbfb_const zero_lt_one]
    norm_num
  obtain ⟨hα_pos, _, _, hdisj⟩ :=
    repairedStepSize_spec hS hη_pos _ hdy_nn hdy_pos hz_lt hdz_nn hε'_pos hf1
  have hcov_rep : (C *ᵥ (x₀ + α_rep • d)) 0 = 1 := by
    rcases hdisj with hinf | ⟨_, ub, hub_gt, hub_lt, _⟩
    · rw [hinf_eq] at hinf
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        using hinf
    · have hub_pos : 0 < ub := hα_pos.trans hub_gt
      have hval : bangForBuckOn S η (P' *ᵥ x₀) (P' *ᵥ d) (C *ᵥ x₀) (C *ᵥ d) ub = 32 / 25 :=
        hbfb_const hub_pos
      linarith
  have hα_mul_Cd : α_rep * (C *ᵥ d) 0 = 121 / 125 := by
    have hmul := hcov_rep
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hCx₀_eq] at hmul
    linarith
  have hCd0_ne : (C *ᵥ d) 0 ≠ 0 := by
    rw [hCd0]
    positivity
  have hα_eq : α_rep = coverTruncStep S (C *ᵥ x₀) (C *ᵥ d) := by
    rw [coverTruncStep_of_nonempty hS, hsup_eq]
    exact eq_div_of_mul_eq hCd0_ne (by linarith)
  have hα_mul_d0 : α_rep * d 0 = 121 / 150 := by
    have hCd_rel : (C *ᵥ d) 0 = (6 / 5) * d 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [C, hd1]
    rw [hCd_rel] at hα_mul_Cd
    linarith
  have hP_rep : (P *ᵥ (x₀ + α_rep • d)) 0 = 129 / 150 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hPx₀_eq, hPd0, ← hd0, hα_mul_d0]
    norm_num
  have hP_rep_le : (P *ᵥ (x₀ + α_rep • d)) 0 ≤ 1 + ε := by
    rw [hP_rep]
    norm_num [ε]
  exact ⟨hP_nn, hP_col, hC_nn, hfeas, hq_lt16, hf16, hcov16, hover16,
    hα_eq, hcov_rep, hP_rep, by linarith, hP_rep_le⟩

end Papers.arxiv_2307_03307
