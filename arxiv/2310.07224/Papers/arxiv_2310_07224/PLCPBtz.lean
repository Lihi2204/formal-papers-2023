module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v2),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07224.PLCPMatrix

/-!
# Linear-Time Dual Reconstruction, Schur-Complement Pivoting, and Appendix Details

Linear-time dual-to-primal reconstruction (`plcpBtzUpdate`), literal loop counterexample
(`exists_plcpBtzLiteral_counterexample_fin4`), and Appendix C.1 contiguous-basis minimum-ratio
tests, affine budget evaluation, and Schur-complement updates from Section 3.1, Appendix B.1, and
Appendix C.1 of Jake Roth and Ying Cui, *On $O(n)$ Algorithms for Projection onto the Top-$k$-sum
Constraint* (`arXiv:2310.07224v2`).

## Main declarations

- `plcpBtzUpdate`, `plcpBtzUpdate_eq`, `plcpBtzLiteral`,
  `exists_plcpBtzLiteral_counterexample_fin4`.
- `plcpMinRatioLeft`, `plcpMinRatioRight`, `plcpNextLambda`, `plcpBasisDualSub_nonneg_of_le`,
  `isLCPSolution_plcpBasisDual_between`, `plcpBasisPrimalBudget`, `tridiagInv_diag_lt_k`,
  `inner_topOnesVec_plcpBasisPrimal`, `plcpBasisRoot`, `plcpBasisPrimalBudget_plcpBasisRoot`,
  `plcpBasisRoot_mem_Ioc`.
- `plcpSchurSigma`, `plcpSchurLeft_entry`, `plcpSchurLeft_a`, `plcpSchurLeft_k`,
  `plcpSchurLeft_b`, `plcpSchurRight_entry`, `plcpSchurRight_a`, `plcpSchurRight_k`,
  `plcpSchurRight_b`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v2`):

- Appendix C.1 (`\label{apx:detail:plcp}`, unlabelled
  optimal-parameter equation on line 2015, and Schur-complement updates): `plcpMinRatioLeft`,
  `plcpMinRatioRight`, `plcpNextLambda`, `isLCPSolution_plcpBasisDual_between`,
  `plcpBasisPrimalBudget`, `plcpBasisRoot`, `plcpSchurSigma`, `plcpSchurLeft_a`,
  `plcpSchurLeft_k`, `plcpSchurLeft_b`, `plcpSchurRight_a`, `plcpSchurRight_k`,
  `plcpSchurRight_b`.
- Section 3.1 and Appendix B.1: `plcpBtzUpdate`, `plcpBtzUpdate_eq`, `plcpBtzLiteral`,
  `exists_plcpBtzLiteral_counterexample_fin4`.

## Formalization Notes

- Statement discrepancies in `\label{alg:Btz}` (`topksum.tex`,
  lines 883 and 892): in Loop 1 (line 883), the conditional update writes `c = c + \lambda`
  instead of `c = c + i \cdot \lambda` (omitting the multiplier `i` on entry
  `m - i + 1 = \prescript{}{k}{\xi}` of `\mathrm{reverse}(-q^\lambda_\xi)`), and in Loop 2
  (line 892), the conditional update writes `c = c + \lambda` instead of `c = c - \lambda`. The
  repaired procedure is formalized in `plcpBtzUpdate` (`plcpBtzUpdate_eq`), and
  `exists_plcpBtzLiteral_counterexample_fin4` exhibits a concrete `Fin 4` sorted infeasible input
  (`k = 2`, `r = 0`, `x₀ = (4, 4, 2, 0)`) on which `plcpBtzLiteral` differs from
  `y + D_{:, \xi}^\top z_\xi` and exits `topKSumBall 4 2 0`.
-/

@[expose] public section

namespace Papers.arxiv_2310_07224

open Finset Matrix

/-! ### 1. Linear-time dual-to-primal update (`alg:Btz` / Lemma 3) -/

section BtzUpdate

/-- Repaired linear-time (`O(|ξ|)`, `2 * (b - a + 1)` scalar loop steps) dual-to-primal update
computing `y + D_{:, ξ}ᵀ z_ξ` from contiguous basis endpoints `a ≤ b < n - 1`, `0`-indexed
in-basis offset `kXi`, dual multiplier `lam`, and initial vector `x₀`. Loop 1 scales `lam` by
`(s.1 + 1 : ℝ)` and Loop 2 subtracts `lam` when crossing `kXi`. -/
noncomputable def plcpBtzUpdate {n : ℕ} (a b kXi : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let m := b - a + 1
  let cSum : ℝ := Fin.foldl m (fun acc (s : Fin m) ↦
    let j := b - s.1
    let iReal : ℝ := (s.1 : ℝ) + 1
    let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
    let acc' := acc + iReal * diff
    if m - 1 - s.1 = kXi then acc' + iReal * lam else acc') 0
  let c₀ : ℝ := cSum / ((m : ℝ) + 1)
  let y₀ : Fin n → ℝ := Function.update y.ofLp ⟨a, by omega⟩ (y.ofLp ⟨a, by omega⟩ + c₀)
  let res := Fin.foldl m (fun (st : (Fin n → ℝ) × ℝ) (r : Fin m) ↦
    let j := a + r.1
    let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
    let c' := st.2 - diff
    let c'' := if r.1 = kXi then c' - lam else c'
    let idx : Fin n := ⟨j + 1, by omega⟩
    (Function.update st.1 idx (st.1 idx + c''), c'')) (y₀, c₀)
  WithLp.toLp 2 res.1

theorem plcpBtzUpdate_def {n : ℕ} (a b kXi : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    plcpBtzUpdate a b kXi hab hb lam x₀ y =
      let m := b - a + 1
      let cSum : ℝ := Fin.foldl m (fun acc (s : Fin m) ↦
        let j := b - s.1
        let iReal : ℝ := (s.1 : ℝ) + 1
        let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
        let acc' := acc + iReal * diff
        if m - 1 - s.1 = kXi then acc' + iReal * lam else acc') 0
      let c₀ : ℝ := cSum / ((m : ℝ) + 1)
      let y₀ : Fin n → ℝ := Function.update y.ofLp ⟨a, by omega⟩ (y.ofLp ⟨a, by omega⟩ + c₀)
      let res := Fin.foldl m (fun (st : (Fin n → ℝ) × ℝ) (r : Fin m) ↦
        let j := a + r.1
        let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
        let c' := st.2 - diff
        let c'' := if r.1 = kXi then c' - lam else c'
        let idx : Fin n := ⟨j + 1, by omega⟩
        (Function.update st.1 idx (st.1 idx + c''), c'')) (y₀, c₀)
      WithLp.toLp 2 res.1 := rfl

/-- Unscaled cumulative-sum variant adding `lam` directly in both passes rather than weighting the
first pass by `s.1 + 1` and subtracting `lam` in the second pass. -/
noncomputable def plcpBtzLiteral {n : ℕ} (a b kXi : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let m := b - a + 1
  let cSum : ℝ := Fin.foldl m (fun acc (s : Fin m) ↦
    let j := b - s.1
    let iReal : ℝ := (s.1 : ℝ) + 1
    let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
    let acc' := acc + iReal * diff
    if m - 1 - s.1 = kXi then acc' + lam else acc') 0
  let c₀ : ℝ := cSum / ((m : ℝ) + 1)
  let y₀ : Fin n → ℝ := Function.update y.ofLp ⟨a, by omega⟩ (y.ofLp ⟨a, by omega⟩ + c₀)
  let res := Fin.foldl m (fun (st : (Fin n → ℝ) × ℝ) (r : Fin m) ↦
    let j := a + r.1
    let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
    let c' := st.2 - diff
    let c'' := if r.1 = kXi then c' + lam else c'
    let idx : Fin n := ⟨j + 1, by omega⟩
    (Function.update st.1 idx (st.1 idx + c''), c'')) (y₀, c₀)
  WithLp.toLp 2 res.1

theorem plcpBtzLiteral_def {n : ℕ} (a b kXi : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    plcpBtzLiteral a b kXi hab hb lam x₀ y =
      let m := b - a + 1
      let cSum : ℝ := Fin.foldl m (fun acc (s : Fin m) ↦
        let j := b - s.1
        let iReal : ℝ := (s.1 : ℝ) + 1
        let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
        let acc' := acc + iReal * diff
        if m - 1 - s.1 = kXi then acc' + lam else acc') 0
      let c₀ : ℝ := cSum / ((m : ℝ) + 1)
      let y₀ : Fin n → ℝ := Function.update y.ofLp ⟨a, by omega⟩ (y.ofLp ⟨a, by omega⟩ + c₀)
      let res := Fin.foldl m (fun (st : (Fin n → ℝ) × ℝ) (r : Fin m) ↦
        let j := a + r.1
        let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
        let c' := st.2 - diff
        let c'' := if r.1 = kXi then c' + lam else c'
        let idx : Fin n := ⟨j + 1, by omega⟩
        (Function.update st.1 idx (st.1 idx + c''), c'')) (y₀, c₀)
      WithLp.toLp 2 res.1 := rfl

private lemma foldl_add_eq_sum (m : ℕ) (f : Fin m → ℝ) (init : ℝ) :
    Fin.foldl m (fun acc s ↦ acc + f s) init = init + ∑ s : Fin m, f s := by
  induction m with
  | zero => simp [Fin.foldl_zero]
  | succ m ih => rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc]; ring

private lemma transpose_diffMatrix_mulVec_plcpBasisDual_apply {n a b k : ℕ} (hab : a ≤ b)
    (hb : b < n - 1) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (idx : Fin n) :
    ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k hab hb lam x₀) idx =
      if _h : a ≤ idx.1 ∧ idx.1 ≤ b + 1 then
        let zSub := plcpBasisDualSub a b k hab hb lam x₀
        (if hr1 : idx.1 - a < b - a + 1 then zSub ⟨idx.1 - a, hr1⟩ else 0) -
          if _hr0 : 0 < idx.1 - a then zSub ⟨idx.1 - a - 1, by omega⟩ else 0
      else 0 := by
  rw [transpose_diffMatrix_mulVec_apply]
  set zSub := plcpBasisDualSub a b k hab hb lam x₀
  by_cases hmem : a ≤ idx.1 ∧ idx.1 ≤ b + 1
  · rw [dite_eq_left hmem]; dsimp only; congr 1
    · by_cases hr1 : idx.1 - a < b - a + 1
      · rw [dite_eq_left (by omega : idx.1 < n - 1), dite_eq_left hr1, plcpBasisDual_apply,
          dite_eq_left (by omega : a ≤ idx.1 ∧ idx.1 ≤ b)]
      · rw [dite_eq_right hr1]; split_ifs with hj1
        · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
        · rfl
    · by_cases hr0 : 0 < idx.1 - a
      · rw [dite_eq_left (by omega : 0 < idx.1), dite_eq_left hr0, plcpBasisDual_apply,
          dite_eq_left (by omega : a ≤ idx.1 - 1 ∧ idx.1 - 1 ≤ b)]
        congr 1; ext; dsimp; omega
      · rw [dite_eq_right hr0]; split_ifs with hj0
        · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
        · rfl
  · rw [dite_eq_right hmem]
    have h1 : (if hj1 : idx.1 < n - 1 then plcpBasisDual a b k hab hb lam x₀ ⟨idx.1, hj1⟩
        else 0) = 0 := by
      split_ifs with hj1
      · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
      · rfl
    have h2 : (if _ : 0 < idx.1 then plcpBasisDual a b k hab hb lam x₀ ⟨idx.1 - 1, by omega⟩
        else 0) = 0 := by
      split_ifs with hj0
      · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
      · rfl
    rw [h1, h2, sub_self]

/-- Two-pass cumulative-sum evaluation: for any contiguous basis `[a, b]` containing `k - 1`
(`a ≤ k - 1`, `k - 1 ≤ b`, `b < n - 1`), `plcpBtzUpdate` computes
`y + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k hab hb lam x₀)` in `b - a + 1` loop
iterations per pass. -/
theorem plcpBtzUpdate_eq {n a b k : ℕ} (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb : b < n - 1)
    (lam : ℝ) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    plcpBtzUpdate a b (k - 1 - a) (hak.trans hkb) hb lam x₀ y =
      y + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k (hak.trans hkb) hb lam x₀) := by
  have hab : a ≤ b := hak.trans hkb
  set m := b - a + 1
  set kXi := k - 1 - a
  let v : Fin m → ℝ := fun p ↦
    -(diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb p) +
      if a ≤ k - 1 ∧ k - 1 ≤ b ∧ p.1 = kXi then lam else 0
  have hv_simp : ∀ p : Fin m,
      v p = -(x₀.ofLp ⟨a + p.1, by omega⟩ - x₀.ofLp ⟨a + p.1 + 1, by omega⟩) +
        if p.1 = kXi then lam else 0 := fun p ↦ by
    dsimp only [v]; rw [diffMatrix_mulVec_apply]; simp only [plcpContigEmb_val, hak, hkb, true_and]
  set zSub := plcpBasisDualSub a b k hab hb lam x₀
  let wSub : Fin (m + 1) → ℝ := fun r ↦
    (if hr1 : r.1 < m then zSub ⟨r.1, hr1⟩ else 0) -
      if _hr0 : 0 < r.1 then zSub ⟨r.1 - 1, by omega⟩ else 0
  have hwSub_explicit : ∀ r : Fin (m + 1),
      wSub r = ∑ p : Fin m,
        ((if r.1 ≤ p.1 then (m : ℝ) - (p.1 : ℝ) else -((p.1 : ℝ) + 1)) / ((m : ℝ) + 1)) * v p := by
    intro r
    let e : Fin m ≃ Fin (m + 1 - 1) := finCongr (Nat.add_sub_cancel m 1).symm
    have hzSub_eq : ∀ q : Fin m, zSub q =
        ∑ p : Fin m, tridiagInv (m + 1 - 1) (e q) (e p) * v p := fun q ↦ by
      dsimp only [zSub, v, kXi, m]
      rw [plcpBasisDualSub_def, mulVec, dotProduct]
      refine sum_congr rfl fun p _ ↦ ?_
      simp only [tridiagInv_apply, e, finCongr_apply, Fin.val_cast, Nat.add_sub_cancel]
    have hlhs : wSub r =
        (((diffMatrix (m + 1))ᵀ * tridiagInv (m + 1 - 1)) *ᵥ (v ∘ e.symm)) r := by
      rw [← mulVec_mulVec, transpose_diffMatrix_mulVec_apply]
      dsimp only [wSub]
      refine congrArg₂ (· - ·) ?_ ?_
      · by_cases hr1 : r.1 < m
        · rw [dite_eq_left hr1, dite_eq_left (by omega : r.1 < m + 1 - 1), hzSub_eq ⟨r.1, hr1⟩]
          dsimp only [mulVec, dotProduct]; rw [← Equiv.sum_comp e]
          exact sum_congr rfl fun p _ ↦ by simp [e]
        · rw [dite_eq_right hr1, dite_eq_right (by omega : ¬ r.1 < m + 1 - 1)]
      · by_cases hr0 : 0 < r.1
        · rw [dite_eq_left hr0, dite_eq_left hr0, hzSub_eq ⟨r.1 - 1, by omega⟩]
          dsimp only [mulVec, dotProduct]; rw [← Equiv.sum_comp e]
          exact sum_congr rfl fun p _ ↦ by simp [e]
        · rw [dite_eq_right hr0, dite_eq_right hr0]
    rw [hlhs]; dsimp only [mulVec, dotProduct]; rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [transpose_diffMatrix_mul_tridiagInv_apply (m + 1) r (e p)]
    have hm_sub : (m + 1 - 1 : ℕ) = m := Nat.add_sub_cancel m 1
    simp [e, hm_sub]
  have hwSub_zero : wSub 0 =
      (∑ s : Fin m, ((s.1 : ℝ) + 1) * v ⟨m - 1 - s.1, by omega⟩) / ((m : ℝ) + 1) := by
    rw [hwSub_explicit 0]
    have hterm : ∀ p : Fin m,
        ((if (0 : Fin (m + 1)).1 ≤ p.1 then (m : ℝ) - (p.1 : ℝ) else -((p.1 : ℝ) + 1)) /
          ((m : ℝ) + 1)) * v p = ((m : ℝ) - (p.1 : ℝ)) * v p / ((m : ℝ) + 1) := fun p ↦ by
      rw [Fin.val_zero, ite_eq_left (Nat.zero_le p.1), div_mul_eq_mul_div]
    simp_rw [hterm, ← sum_div]; congr 1
    let rev : Fin m ≃ Fin m :=
      { toFun := fun s ↦ ⟨m - 1 - s.1, by omega⟩
        invFun := fun s ↦ ⟨m - 1 - s.1, by omega⟩
        left_inv := fun s ↦ by ext; dsimp; omega
        right_inv := fun s ↦ by ext; dsimp; omega }
    rw [← Equiv.sum_comp rev]
    refine sum_congr rfl fun s _ ↦ ?_
    have hcast : (m : ℝ) - ((rev s).1 : ℝ) = (s.1 : ℝ) + 1 := by
      change (m : ℝ) - ((m - 1 - s.1 : ℕ) : ℝ) = (s.1 : ℝ) + 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; rfl
  have hwSub_step : ∀ r : Fin m,
      wSub ⟨r.1 + 1, by omega⟩ = wSub ⟨r.1, by omega⟩ - v r := fun r ↦ by
    suffices hsub : wSub ⟨r.1 + 1, by omega⟩ - wSub ⟨r.1, by omega⟩ = -v r by linarith
    rw [hwSub_explicit ⟨r.1 + 1, by omega⟩, hwSub_explicit ⟨r.1, by omega⟩, ← sum_sub_distrib]
    have hdiff : ∀ p : Fin m,
        ((if (⟨r.1 + 1, by omega⟩ : Fin (m + 1)).1 ≤ p.1 then (m : ℝ) - (p.1 : ℝ)
            else -((p.1 : ℝ) + 1)) / ((m : ℝ) + 1)) * v p -
          ((if (⟨r.1, by omega⟩ : Fin (m + 1)).1 ≤ p.1 then (m : ℝ) - (p.1 : ℝ)
            else -((p.1 : ℝ) + 1)) / ((m : ℝ) + 1)) * v p =
        if p = r then -v r else 0 := fun p ↦ by
      dsimp only
      rcases lt_trichotomy p.1 r.1 with hlt | heq | hgt
      · rw [ite_eq_right fun h ↦ hlt.ne (congrArg Fin.val h),
          ite_eq_right (by omega : ¬ r.1 + 1 ≤ p.1), ite_eq_right (by omega : ¬ r.1 ≤ p.1)]; ring
      · have hp : p = r := Fin.ext heq
        rw [ite_eq_left hp, hp, ite_eq_right (by omega : ¬ r.1 + 1 ≤ r.1), ite_eq_left (le_refl _)]
        have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
      · rw [ite_eq_right fun h ↦ hgt.ne' (congrArg Fin.val h),
          ite_eq_left (by omega : r.1 + 1 ≤ p.1), ite_eq_left (by omega : r.1 ≤ p.1)]; ring
    simp_rw [hdiff]; simp
  rw [plcpBtzUpdate_def]; dsimp only
  have hcSum_eq :
      Fin.foldl m (fun acc (s : Fin m) ↦
        let j := b - s.1
        let iReal : ℝ := (s.1 : ℝ) + 1
        let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
        let acc' := acc + iReal * diff
        if m - 1 - s.1 = kXi then acc' + iReal * lam else acc') 0 =
      ∑ s : Fin m, ((s.1 : ℝ) + 1) * v ⟨m - 1 - s.1, by omega⟩ := by
    have hstep : (fun acc (s : Fin m) ↦
        let j := b - s.1
        let iReal : ℝ := (s.1 : ℝ) + 1
        let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
        let acc' := acc + iReal * diff
        if m - 1 - s.1 = kXi then acc' + iReal * lam else acc') =
        fun acc (s : Fin m) ↦ acc + ((s.1 : ℝ) + 1) * v ⟨m - 1 - s.1, by omega⟩ := by
      ext acc s; rw [hv_simp ⟨m - 1 - s.1, by omega⟩]
      have hidx1 : (⟨a + (m - 1 - s.1), by omega⟩ : Fin n) = ⟨b - s.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨a + (m - 1 - s.1) + 1, by omega⟩ : Fin n) = ⟨b - s.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only; rw [hidx1, hidx2]; split_ifs <;> ring
    rw [hstep, foldl_add_eq_sum, zero_add]
  set c₀ := (Fin.foldl m (fun acc (s : Fin m) ↦
    let j := b - s.1
    let iReal : ℝ := (s.1 : ℝ) + 1
    let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
    let acc' := acc + iReal * diff
    if m - 1 - s.1 = kXi then acc' + iReal * lam else acc') 0) / ((m : ℝ) + 1)
  have hc₀_eq : c₀ = wSub 0 := by dsimp [c₀]; rw [hcSum_eq, hwSub_zero]
  set y₀ : Fin n → ℝ := Function.update y.ofLp ⟨a, by omega⟩ (y.ofLp ⟨a, by omega⟩ + c₀)
  let stepFn : (Fin n → ℝ) × ℝ → Fin m → (Fin n → ℝ) × ℝ := fun st r ↦
    let j := a + r.1
    let diff := -(x₀.ofLp ⟨j, by omega⟩ - x₀.ofLp ⟨j + 1, by omega⟩)
    let c' := st.2 - diff
    let c'' := if r.1 = kXi then c' - lam else c'
    let idx : Fin n := ⟨j + 1, by omega⟩
    (Function.update st.1 idx (st.1 idx + c''), c'')
  have hloop2 : ∀ (t : ℕ) (ht : t ≤ m),
      let st := Fin.foldl t (fun acc (r : Fin t) ↦ stepFn acc ⟨r.1, by omega⟩) (y₀, c₀)
      st.2 = wSub ⟨t, by omega⟩ ∧
        ∀ idx : Fin n, st.1 idx = y.ofLp idx +
          if _h : a ≤ idx.1 ∧ idx.1 ≤ a + t then wSub ⟨idx.1 - a, by omega⟩ else 0 := by
    intro t; induction t with
    | zero =>
      intro ht; simp only [Fin.foldl_zero, Nat.add_zero]
      refine ⟨hc₀_eq, fun idx ↦ ?_⟩
      by_cases hia : idx = ⟨a, by omega⟩
      · subst hia; simp [y₀, hc₀_eq]
      · have : idx.1 ≠ a := fun h ↦ hia (Fin.ext h)
        dsimp only [y₀]; rw [Function.update_of_ne hia, dite_eq_right (by omega), add_zero]
    | succ t ih =>
      intro ht; rw [Fin.foldl_succ_last]
      obtain ⟨hc_prev, hy_prev⟩ := ih (Nat.le_of_succ_le ht)
      set prev := Fin.foldl t (fun acc (r : Fin t) ↦ stepFn acc ⟨r.1, by omega⟩) (y₀, c₀)
      have hprev_def : Fin.foldl t (fun x1 (x2 : Fin t) ↦ stepFn x1 ⟨x2.castSucc.1, by omega⟩)
          (y₀, c₀) = prev := rfl
      have hlast_def : (⟨(Fin.last t).1, ht⟩ : Fin m) = ⟨t, ht⟩ := rfl
      rw [hprev_def, hlast_def]
      have hc_next : (stepFn prev ⟨t, ht⟩).2 = wSub ⟨t + 1, by omega⟩ := by
        dsimp only [stepFn]; rw [hc_prev, hwSub_step ⟨t, ht⟩, hv_simp ⟨t, ht⟩]
        dsimp only; split_ifs <;> ring
      refine ⟨hc_next, fun idx ↦ ?_⟩
      have hupd : (stepFn prev ⟨t, ht⟩).1 =
          Function.update prev.1 ⟨a + t + 1, by omega⟩
            (prev.1 ⟨a + t + 1, by omega⟩ + wSub ⟨t + 1, by omega⟩) := by
        change Function.update prev.1 ⟨a + t + 1, by omega⟩
          (prev.1 ⟨a + t + 1, by omega⟩ + (stepFn prev ⟨t, ht⟩).2) = _
        rw [hc_next]
      rw [hupd]
      by_cases hidx : idx = ⟨a + t + 1, by omega⟩
      · subst hidx
        rw [Function.update_self, hy_prev, dite_eq_right (by dsimp; omega), add_zero,
          dite_eq_left (by dsimp; omega)]
        congr 1; congr 1; ext; dsimp; omega
      · rw [Function.update_of_ne hidx, hy_prev]
        have : idx.1 ≠ a + t + 1 := fun h ↦ hidx (Fin.ext h)
        have hiff : (a ≤ idx.1 ∧ idx.1 ≤ a + t) ↔ (a ≤ idx.1 ∧ idx.1 ≤ a + (t + 1)) := by omega
        by_cases h1 : a ≤ idx.1 ∧ idx.1 ≤ a + t
        · rw [dite_eq_left h1, dite_eq_left (hiff.mp h1)]
        · rw [dite_eq_right h1, dite_eq_right (mt hiff.mpr h1)]
  obtain ⟨_, hy_final⟩ := hloop2 m (le_refl m)
  have hfold_eq : Fin.foldl m (fun acc (r : Fin m) ↦ stepFn acc ⟨r.1, r.isLt⟩) (y₀, c₀) =
      Fin.foldl m stepFn (y₀, c₀) := rfl
  rw [hfold_eq] at hy_final
  ext idx
  change (Fin.foldl m stepFn (y₀, c₀)).1 idx =
    y.ofLp idx + ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k hab hb lam x₀) idx
  rw [hy_final idx, transpose_diffMatrix_mulVec_plcpBasisDual_apply]
  have ham : a + m = b + 1 := by omega
  by_cases hmem : a ≤ idx.1 ∧ idx.1 ≤ b + 1
  · have hmem' : a ≤ idx.1 ∧ idx.1 ≤ a + m := by omega
    rw [dite_eq_left hmem', dite_eq_left hmem]
  · have hmem' : ¬ (a ≤ idx.1 ∧ idx.1 ≤ a + m) := by omega
    rw [dite_eq_right hmem', dite_eq_right hmem]

/-- Concrete `Fin 4` counterexample (`k = 2`, `r = 0`, `x₀ = (4, 4, 2, 0)`, optimal contiguous
basis `[0, 1]`, `lam = 5`) showing that `plcpBtzLiteral` differs from `y + D_{:, ξ}ᵀ z_ξ` and
produces a vector outside `topKSumBall 4 2 0`, whereas `plcpBtzUpdate` recovers
`projTopKSumBall`. -/
theorem exists_plcpBtzLiteral_counterexample_fin4 :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 4)) (lam : ℝ),
      Antitone x₀.ofLp ∧ 0 < topKSum 2 x₀ ∧ 0 ≤ lam ∧
        Complementarity.IsLCPSolution (plcpMatrix 4)
          (diffMatrix 4 *ᵥ x₀.ofLp - lam • Pi.single 1 1)
          (plcpBasisDual 0 1 2 (Nat.zero_le 1) (by decide) lam x₀) ∧
        plcpBtzUpdate 0 1 1 (Nat.zero_le 1) (by decide) lam x₀ (x₀ - lam • topOnesVec 4 2) =
          projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) 0 x₀ ∧
        plcpBtzLiteral 0 1 1 (Nat.zero_le 1) (by decide) lam x₀ (x₀ - lam • topOnesVec 4 2) ≠
          (x₀ - lam • topOnesVec 4 2) +
            WithLp.toLp 2 ((diffMatrix 4)ᵀ *ᵥ
              plcpBasisDual 0 1 2 (Nat.zero_le 1) (by decide) lam x₀) ∧
        plcpBtzLiteral 0 1 1 (Nat.zero_le 1) (by decide) lam x₀ (x₀ - lam • topOnesVec 4 2) ∉
          topKSumBall 4 2 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4, 4, 2, 0]
  have hx₀_anti : Antitone x₀.ofLp := by
    rw [antitone_iff_diffMatrix_mulVec_nonneg]
    intro i; rw [Pi.zero_apply, diffMatrix_mulVec_apply]
    fin_cases i <;> norm_num [x₀]
  have hx₀_pos : 0 < topKSum 2 x₀ := by
    rw [topKSum_of_antitone hx₀_anti 2, Fin.sum_univ_four]; norm_num [x₀]
  set z := plcpBasisDual 0 1 2 (Nat.zero_le 1) (by decide) 5 x₀
  have hq_vals : ∀ i : Fin 3, (diffMatrix 4 *ᵥ x₀.ofLp) i = (![0, 2, 2] : Fin 3 → ℝ) i := fun i ↦ by
    rw [diffMatrix_mulVec_apply]; fin_cases i <;> norm_num [x₀]
  have hz_vals : z = ![1, 2, 0] := by
    ext j; dsimp only [z]
    rw [plcpBasisDual_apply]
    fin_cases j
    · rw [dite_eq_left (by decide), plcpBasisDualSub_def, mulVec, dotProduct, Fin.sum_univ_two]
      simp only [tridiagInv_apply, plcpContigEmb_def, hq_vals]
      norm_num
    · rw [dite_eq_left (by decide), plcpBasisDualSub_def, mulVec, dotProduct, Fin.sum_univ_two]
      simp only [tridiagInv_apply, plcpContigEmb_def, hq_vals]
      norm_num
    · rw [dite_eq_right (by decide)]; rfl
  have hz_lcp : Complementarity.IsLCPSolution (plcpMatrix 4)
      (diffMatrix 4 *ᵥ x₀.ofLp - (5 : ℝ) • Pi.single 1 1) z := by
    rw [Complementarity.isLCPSolution_iff, hz_vals]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Pi.add_apply, plcpMatrix_mulVec_apply, Pi.sub_apply, hq_vals]
      fin_cases i <;> norm_num
    · rw [Pi.add_apply, plcpMatrix_mulVec_apply, Pi.sub_apply, hq_vals]
      fin_cases i <;> norm_num
  set y : EuclideanSpace ℝ (Fin 4) := x₀ - (5 : ℝ) • topOnesVec 4 2
  have hupd : plcpBtzUpdate 0 1 1 (Nat.zero_le 1) (by decide) 5 x₀ y =
      y + WithLp.toLp 2 ((diffMatrix 4)ᵀ *ᵥ z) :=
    plcpBtzUpdate_eq (k := 2) (Nat.zero_le 1) (le_refl 1) (by decide) 5 x₀ y
  have htrue_zero : y + WithLp.toLp 2 ((diffMatrix 4)ᵀ *ᵥ z) = 0 := by
    ext idx
    change y.ofLp idx + ((diffMatrix 4)ᵀ *ᵥ z) idx = 0
    rw [hz_vals, transpose_diffMatrix_mulVec_apply]
    simp only [y, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      topOnesVec_ofLp_apply]
    fin_cases idx <;> norm_num [x₀]
  have hproj : y + WithLp.toLp 2 ((diffMatrix 4)ᵀ *ᵥ z) =
      projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) 0 x₀ := by
    refine plcpPrimal_eq_projTopKSumBall_of_antitone (by decide : 1 ≤ 2) (by decide : 2 < 4)
      (by norm_num) hx₀_anti hz_lcp ?_
    rw [htrue_zero, inner_zero_right]
  set yLit := plcpBtzLiteral 0 1 1 (Nat.zero_le 1) (by decide) 5 x₀ y
  have hyLit_two : yLit.ofLp 2 = 10 := by
    have hy2 : y.ofLp 2 = 2 := by simp [y, topOnesVec_ofLp_apply, x₀]
    rw [show yLit.ofLp 2 =
        (plcpBtzLiteral 0 1 1 (Nat.zero_le 1) (by decide) 5 x₀ y).ofLp 2 from rfl,
      plcpBtzLiteral_def]
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_last, Fin.val_castSucc]
    norm_num [x₀, hy2, Function.update_apply]
  have hyLit_three : yLit.ofLp 3 = 0 := by
    have hy3 : y.ofLp 3 = 0 := by simp [y, topOnesVec_ofLp_apply, x₀]
    rw [show yLit.ofLp 3 =
        (plcpBtzLiteral 0 1 1 (Nat.zero_le 1) (by decide) 5 x₀ y).ofLp 3 from rfl,
      plcpBtzLiteral_def]
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_last, Fin.val_castSucc]
    norm_num [x₀, hy3, Function.update_apply]
  refine ⟨x₀, 5, hx₀_anti, hx₀_pos, by norm_num, hz_lcp, hupd.trans hproj, ?_, ?_⟩
  · intro heq
    rw [htrue_zero] at heq
    have h2 : yLit.ofLp 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 2) heq
    linarith
  · rw [mem_topKSumBall_iff]
    intro hle
    have hsub := sum_finset_le_topKSum (k := 2) (S := ({2, 3} : Finset (Fin 4))) (by decide) yLit
    have h23 : ∑ idx ∈ ({2, 3} : Finset (Fin 4)), yLit.ofLp idx = 10 := by
      rw [sum_pair (by decide), hyLit_two, hyLit_three, add_zero]
    linarith

end BtzUpdate

/-! ### 2. Contiguous-basis pivoting mechanics and Schur-complement updates (`apx:detail:plcp`) -/

section PivotingMechanics

/-- Left minimum-ratio breakpoint `λᵃ = (q_{a - 1} - z_a(0)) / (M_{ξ, ξ}⁻¹)_{k - 1 - a, 0}`
when `0 < a`. -/
noncomputable def plcpMinRatioLeft {n : ℕ} (a b k : ℕ) (ha : 0 < a) (hak : a ≤ k - 1)
    (hkb : k - 1 ≤ b) (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩ -
      plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨0, by omega⟩) /
    tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨0, by omega⟩

theorem plcpMinRatioLeft_def {n : ℕ} (a b k : ℕ) (ha : 0 < a) (hak : a ≤ k - 1)
    (hkb : k - 1 ≤ b) (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpMinRatioLeft a b k ha hak hkb hb x₀ =
      ((diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩ -
          plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨0, by omega⟩) /
        tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨0, by omega⟩ := rfl

/-- Right minimum-ratio breakpoint
`λᵇ = (q_{b + 1} - z_b(0)) / (M_{ξ, ξ}⁻¹)_{k - 1 - a, b - a}` when `b + 1 < n - 1`. -/
noncomputable def plcpMinRatioRight {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb1 : b + 1 < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩ -
      plcpZeroDualSub a b (hak.trans hkb) (by omega) x₀ ⟨b - a, by omega⟩) /
    tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨b - a, by omega⟩

theorem plcpMinRatioRight_def {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb1 : b + 1 < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpMinRatioRight a b k hak hkb hb1 x₀ =
      ((diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩ -
          plcpZeroDualSub a b (hak.trans hkb) (by omega) x₀ ⟨b - a, by omega⟩) /
        tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨b - a, by omega⟩ := rfl

/-- Guarded next breakpoint `λ⁺` on contiguous basis `[a, b]` (`0`-indexed): takes `min(λᵃ, λᵇ)`
when both neighbors exist, the single active neighbor ratio at an endpoint, and `lamCur` when
`[a, b] = [0, n - 2]` covers all dual indices. -/
noncomputable def plcpNextLambda {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) (lamCur : ℝ) : ℝ :=
  if ha : 0 < a then
    if hb1 : b + 1 < n - 1 then
      min (plcpMinRatioLeft a b k ha hak hkb hb x₀) (plcpMinRatioRight a b k hak hkb hb1 x₀)
    else plcpMinRatioLeft a b k ha hak hkb hb x₀
  else
    if hb1 : b + 1 < n - 1 then plcpMinRatioRight a b k hak hkb hb1 x₀
    else lamCur

theorem plcpNextLambda_def {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) (lamCur : ℝ) :
    plcpNextLambda a b k hak hkb hb x₀ lamCur =
      if ha : 0 < a then
        if hb1 : b + 1 < n - 1 then
          min (plcpMinRatioLeft a b k ha hak hkb hb x₀) (plcpMinRatioRight a b k hak hkb hb1 x₀)
        else plcpMinRatioLeft a b k ha hak hkb hb x₀
      else
        if hb1 : b + 1 < n - 1 then plcpMinRatioRight a b k hak hkb hb1 x₀
        else lamCur := rfl

/-- Coordinatewise nonnegativity of `plcpBasisDualSub` persists for all `lam ≥ lam₀` whenever
it holds at `lam₀`. -/
theorem plcpBasisDualSub_nonneg_of_le {n a b k : ℕ} (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) {x₀ : EuclideanSpace ℝ (Fin n)} {lam₀ lam : ℝ} (hlam : lam₀ ≤ lam)
    (hz₀ : ∀ i : Fin (b - a + 1), 0 ≤ plcpBasisDualSub a b k (hak.trans hkb) hb lam₀ x₀ i)
    (i : Fin (b - a + 1)) : 0 ≤ plcpBasisDualSub a b k (hak.trans hkb) hb lam x₀ i := by
  rw [plcpBasisDualSub_eq_zero_add hak hkb hb lam]
  have hi₀ := hz₀ i
  rw [plcpBasisDualSub_eq_zero_add hak hkb hb lam₀] at hi₀
  have hpos := (tridiagInv_pos i (⟨k - 1 - a, by omega⟩ : Fin (b - a + 1))).le
  nlinarith [mul_le_mul_of_nonneg_right hlam hpos]

/-- **Subproblem optimality on `[λᵗ, λ⁺]`**: if `x₀` is nonincreasing, `plcpBasisDualSub` is
nonnegative at `lam₀`, and `lam ∈ [lam₀, plcpNextLambda]`, then
`plcpBasisDual a b k ... lam x₀` solves
`LCP(plcpMatrix n, diffMatrix n *ᵥ x₀.ofLp - lam • e_{k - 1})`. -/
theorem isLCPSolution_plcpBasisDual_between {n a b k : ℕ} (hkn : k < n)
    (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb : b < n - 1) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {lam₀ lam : ℝ} (hlam₀ : lam₀ ≤ lam)
    (hlam₁ : lam ≤ plcpNextLambda a b k hak hkb hb x₀ lam ∨ (a = 0 ∧ b + 1 = n - 1))
    (hz₀ : ∀ i : Fin (b - a + 1), 0 ≤ plcpBasisDualSub a b k (hak.trans hkb) hb lam₀ x₀ i) :
    Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - lam • Pi.single (⟨k - 1, by omega⟩ : Fin (n - 1)) 1)
      (plcpBasisDual a b k (hak.trans hkb) hb lam x₀) := by
  have hab := hak.trans hkb
  have hq_nn : ∀ j : Fin (n - 1), 0 ≤ (diffMatrix n *ᵥ x₀.ofLp) j :=
    antitone_iff_diffMatrix_mulVec_nonneg.mp hx₀
  rw [Complementarity.isLCPSolution_iff]
  have hz_nn : ∀ j : Fin (n - 1), 0 ≤ plcpBasisDual a b k hab hb lam x₀ j := fun j ↦ by
    rw [plcpBasisDual_apply]; split_ifs
    · exact plcpBasisDualSub_nonneg_of_le hak hkb hb hlam₀ hz₀ _
    · exact le_rfl
  have hw_nn : ∀ j : Fin (n - 1),
      0 ≤ (plcpMatrix n *ᵥ plcpBasisDual a b k hab hb lam x₀ +
        (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))) j :=
      fun j ↦ by
    by_cases hj : a ≤ j.1 ∧ j.1 ≤ b
    · rw [plcpSlack_plcpBasisDual_of_mem hak hkb hb lam x₀ hj]
    · rw [plcpSlack_plcpBasisDual_of_notMem hak hkb hb lam x₀ hj]
      by_cases hleft : j.1 + 1 = a
      · have ha : 0 < a := by omega
        rw [ite_eq_left hleft]
        have hle_left : lam ≤ plcpMinRatioLeft a b k ha hak hkb hb x₀ := by
          rcases hlam₁ with hle | ⟨ha0, _⟩
          · rw [plcpNextLambda_def, dite_eq_left ha] at hle
            split_ifs at hle
            · exact hle.trans (min_le_left _ _)
            · exact hle
          · omega
        rw [plcpMinRatioLeft_def,
          le_div_iff₀ (tridiagInv_pos (⟨k - 1 - a, by omega⟩ : Fin (b - a + 1)) ⟨0, by omega⟩)]
          at hle_left
        rw [plcpBasisDualSub_eq_zero_add hak hkb hb lam x₀ ⟨0, by omega⟩]
        have hsym : tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨0, by omega⟩ =
            tridiagInv (b - a + 1) ⟨0, by omega⟩ ⟨k - 1 - a, by omega⟩ :=
          (isSymm_tridiagInv (b - a + 1)).apply _ _
        have hj_eq : j = ⟨a - 1, by omega⟩ := by ext; dsimp; omega
        rw [hsym, ← hj_eq] at hle_left; linarith
      · rw [ite_eq_right hleft]
        by_cases hright : b + 1 = j.1
        · have hb1 : b + 1 < n - 1 := hright ▸ j.isLt
          rw [ite_eq_left hright]
          have hle_right : lam ≤ plcpMinRatioRight a b k hak hkb hb1 x₀ := by
            rcases hlam₁ with hle | ⟨_, hb_eq⟩
            · rw [plcpNextLambda_def] at hle
              by_cases ha : 0 < a
              · rw [dite_eq_left ha, dite_eq_left hb1] at hle
                exact hle.trans (min_le_right _ _)
              · rw [dite_eq_right ha, dite_eq_left hb1] at hle; exact hle
            · omega
          rw [plcpMinRatioRight_def,
            le_div_iff₀ (tridiagInv_pos (⟨k - 1 - a, by omega⟩ : Fin (b - a + 1))
              ⟨b - a, by omega⟩)] at hle_right
          rw [plcpBasisDualSub_eq_zero_add hak hkb hb lam x₀ ⟨b - a, by omega⟩]
          have hsym : tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨b - a, by omega⟩ =
              tridiagInv (b - a + 1) ⟨b - a, by omega⟩ ⟨k - 1 - a, by omega⟩ :=
            (isSymm_tridiagInv (b - a + 1)).apply _ _
          have hj_eq : j = ⟨b + 1, hb1⟩ := Fin.ext hright.symm
          rw [hsym, ← hj_eq] at hle_right; linarith
        · rw [ite_eq_right hright, sub_zero]; exact hq_nn j
  refine ⟨hz_nn, hw_nn, fun j ↦ ?_⟩
  by_cases hj : a ≤ j.1 ∧ j.1 ≤ b
  · rw [plcpSlack_plcpBasisDual_of_mem hak hkb hb lam x₀ hj, mul_zero]
  · rw [plcpBasisDual_apply, dite_eq_right hj, zero_mul]

/-- At `lam = lam₀`, if `plcpBasisDualSub` is nonnegative and `lam₀ ≤ plcpNextLambda`, then
`plcpBasisDual a b k ... lam₀ x₀` solves
`LCP(plcpMatrix n, diffMatrix n *ᵥ x₀.ofLp - lam₀ • e_{k-1})`. -/
theorem isLCPSolution_plcpBasisDual_self {n a b k : ℕ} (hkn : k < n)
    (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb : b < n - 1) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {lam : ℝ}
    (hlam₁ : lam ≤ plcpNextLambda a b k hak hkb hb x₀ lam ∨ (a = 0 ∧ b + 1 = n - 1))
    (hz : ∀ i : Fin (b - a + 1), 0 ≤ plcpBasisDualSub a b k (hak.trans hkb) hb lam x₀ i) :
    Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
      (plcpBasisDual a b k (hak.trans hkb) hb lam x₀) :=
  isLCPSolution_plcpBasisDual_between hkn hak hkb hb hx₀ (le_refl lam) hlam₁ hz

/-- Affine top-$k$-sum evaluation `s⁰ - k * lam + z_k(0) + (M_{ξ, ξ}⁻¹)_{k, k} * lam` on a
contiguous basis `[a, b]` containing `k - 1`. -/
noncomputable def plcpBasisPrimalBudget {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  (∑ i ∈ alphaIdx n k, x₀.ofLp i) - (k : ℝ) * lam +
    plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨k - 1 - a, by omega⟩ +
      tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨k - 1 - a, by omega⟩ * lam

theorem plcpBasisPrimalBudget_def {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    plcpBasisPrimalBudget a b k hak hkb hb x₀ lam =
      (∑ i ∈ alphaIdx n k, x₀.ofLp i) - (k : ℝ) * lam +
        plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨k - 1 - a, by omega⟩ +
          tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨k - 1 - a, by omega⟩ * lam := rfl

/-- Diagonal inverse entry `(M_{ξ, ξ}⁻¹)_{k, k}` on a contiguous basis `[a, b]` containing `k - 1`
(`1 ≤ k`, `a ≤ k - 1 ≤ b`) is strictly less than `k` (`0 < k - m⁻¹_{k, k}`). -/
theorem tridiagInv_diag_lt_k {a b k : ℕ} (hk : 1 ≤ k) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) :
    tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨k - 1 - a, by omega⟩ < (k : ℝ) := by
  rw [tridiagInv_apply]
  set m : ℕ := b - a + 1
  set idx : ℕ := k - 1 - a
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [max_self, min_self, div_lt_iff₀ hm_pos]
  have h1 : ((m : ℝ) - (idx : ℝ)) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) idx]
  have h2 : (idx : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : idx + 1 ≤ k)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hid_pos : (0 : ℝ) < (idx : ℝ) + 1 := by positivity
  calc ((m : ℝ) - (idx : ℝ)) * ((idx : ℝ) + 1)
      ≤ (m : ℝ) * ((idx : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 hid_pos.le
    _ ≤ (m : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left h2 hm_nonneg
    _ < (k : ℝ) * ((m : ℝ) + 1) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        nlinarith

/-- Exact affine formula for `inner ℝ (topOnesVec n k)` of the primal vector
`x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k ... lam x₀)`. -/
theorem inner_topOnesVec_plcpBasisPrimal {n a b k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) :
    inner ℝ (topOnesVec n k)
        (x₀ - lam • topOnesVec n k +
          WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k (hak.trans hkb) hb lam x₀)) =
      plcpBasisPrimalBudget a b k hak hkb hb x₀ lam := by
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, inner_topOnesVec_self hkn.le,
    inner_topOnesVec_transpose_diffMatrix_mulVec hk hkn, plcpBasisDual_apply,
    dite_eq_left (by omega : a ≤ k - 1 ∧ k - 1 ≤ b),
    plcpBasisDualSub_eq_zero_add hak hkb hb lam x₀ ⟨k - 1 - a, by omega⟩,
    inner_topOnesVec_left, plcpBasisPrimalBudget_def]
  have hs0 : (∑ i : Fin n, if i.1 < k then x₀.ofLp i else 0) = ∑ i ∈ alphaIdx n k, x₀.ofLp i := by
    rw [alphaIdx_def, sum_filter]
  rw [hs0]; ring

/-- Closed-form root `\bar{λ} = (s⁰ - r + z_k(0)) / (k - (M_{ξ, ξ}⁻¹)_{k, k})` solving
`plcpBasisPrimalBudget = r`. -/
noncomputable def plcpBasisRoot {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((∑ i ∈ alphaIdx n k, x₀.ofLp i) - r +
      plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨k - 1 - a, by omega⟩) /
    ((k : ℝ) - tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨k - 1 - a, by omega⟩)

theorem plcpBasisRoot_def {n : ℕ} (a b k : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpBasisRoot a b k hak hkb hb r x₀ =
      ((∑ i ∈ alphaIdx n k, x₀.ofLp i) - r +
          plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨k - 1 - a, by omega⟩) /
        ((k : ℝ) - tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨k - 1 - a, by omega⟩) := rfl

/-- `plcpBasisPrimalBudget` attains `r` at `lam = plcpBasisRoot`. -/
theorem plcpBasisPrimalBudget_plcpBasisRoot {n a b k : ℕ} (hk : 1 ≤ k) (hak : a ≤ k - 1)
    (hkb : k - 1 ≤ b) (hb : b < n - 1) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpBasisPrimalBudget a b k hak hkb hb x₀ (plcpBasisRoot a b k hak hkb hb r x₀) = r := by
  have hden_pos :
      0 < (k : ℝ) - tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨k - 1 - a, by omega⟩ :=
    sub_pos.mpr (tridiagInv_diag_lt_k hk hak hkb)
  have hden_ne := hden_pos.ne'
  rw [plcpBasisPrimalBudget_def, plcpBasisRoot_def]
  field_simp; ring

/-- Whenever `plcpBasisPrimalBudget ... lam₁ ≤ r < plcpBasisPrimalBudget ... lam₀`, the root
`plcpBasisRoot` lies in `(lam₀, lam₁]`. -/
theorem plcpBasisRoot_mem_Ioc {n a b k : ℕ} (hk : 1 ≤ k) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) {r lam₀ lam₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hgt : r < plcpBasisPrimalBudget a b k hak hkb hb x₀ lam₀)
    (hle : plcpBasisPrimalBudget a b k hak hkb hb x₀ lam₁ ≤ r) :
    lam₀ < plcpBasisRoot a b k hak hkb hb r x₀ ∧ plcpBasisRoot a b k hak hkb hb r x₀ ≤ lam₁ := by
  have hden_pos :
      0 < (k : ℝ) - tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨k - 1 - a, by omega⟩ :=
    sub_pos.mpr (tridiagInv_diag_lt_k hk hak hkb)
  rw [← plcpBasisPrimalBudget_plcpBasisRoot hk hak hkb hb r x₀, plcpBasisPrimalBudget_def,
    plcpBasisPrimalBudget_def] at hgt hle
  constructor <;> nlinarith

/-- Schur complement denominator `σ = 2 - (M_{ξ, ξ}⁻¹)_{1, 1} = (m + 2) / (m + 1)`. -/
noncomputable def plcpSchurSigma (m : ℕ) : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 1)

theorem plcpSchurSigma_def (m : ℕ) : plcpSchurSigma m = ((m : ℝ) + 2) / ((m : ℝ) + 1) := rfl

/-- Equality of `plcpSchurSigma m` with `2 - m⁻¹_{0, 0}` and `2 - m⁻¹_{m-1, m-1}` for `0 < m`. -/
theorem plcpSchurSigma_eq_two_sub_corner (m : ℕ) (hm : 0 < m) :
    plcpSchurSigma m = 2 - tridiagInv m ⟨0, hm⟩ ⟨0, hm⟩ ∧
      plcpSchurSigma m =
        2 - tridiagInv m ⟨m - 1, Nat.sub_lt hm one_pos⟩ ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
  rw [plcpSchurSigma_def, tridiagInv_apply, tridiagInv_apply]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  simp only [Nat.cast_zero, max_self, min_self, hcast]
  constructor <;> field_simp <;> ring

private lemma plcpZeroDualSub_entry_explicit {n a b : ℕ} (hab : a ≤ b) (hb : b < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin (b - a + 1)) :
    plcpZeroDualSub a b hab hb x₀ i =
      -(∑ p : Fin (b - a + 1), tridiagInv (b - a + 1) i p *
          (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb p)) := by
  rw [plcpZeroDualSub_def, Pi.neg_apply, mulVec, dotProduct]

/-- Entry `(i, 0)` of `tridiagInv (m + 1)` expressed via `tridiagInv m` and `plcpSchurSigma m`. -/
theorem tridiagInv_left_step_ratio (m : ℕ) (hm : 0 < m) (i : Fin (m + 1)) :
    tridiagInv (m + 1) i ⟨0, Nat.succ_pos m⟩ =
      if _hi : i.1 = 0 then (1 : ℝ) / plcpSchurSigma m
      else (1 / plcpSchurSigma m) * tridiagInv m ⟨i.1 - 1, by omega⟩ ⟨0, hm⟩ := by
  rw [tridiagInv_apply, plcpSchurSigma_def]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  by_cases hi : i.1 = 0
  · rw [dite_eq_left hi]
    simp only [hi, Nat.cast_zero, max_self, min_self]
    push_cast; field_simp; ring
  · rw [dite_eq_right hi, tridiagInv_apply]
    have h0le : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have h1le : (0 : ℝ) ≤ ((i.1 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero]
    rw [max_eq_left h0le, min_eq_right h0le, max_eq_left h1le, min_eq_right h1le,
      Nat.cast_sub (Nat.pos_of_ne_zero hi)]
    push_cast; field_simp; ring

/-- Interior rank-1 Schur recurrence for `tridiagInv (m + 1)` under left expansion. -/
theorem tridiagInv_left_recurrence (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    tridiagInv (m + 1) ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
      tridiagInv m i j +
        tridiagInv m i ⟨0, hm⟩ *
          (tridiagInv m ⟨0, hm⟩ j / plcpSchurSigma m) := by
  rw [tridiagInv_apply, tridiagInv_apply, tridiagInv_apply, tridiagInv_apply, plcpSchurSigma_def]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have h0i : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have h0j : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  simp only [Nat.cast_zero, max_eq_left h0i, min_eq_right h0i, max_eq_right h0j, min_eq_left h0j]
  rcases le_total i.1 j.1 with hij | hji
  · have hijR : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
    have hmax : max ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
      push_cast; exact max_eq_right (by linarith)
    have hmin : min ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by
      push_cast; exact min_eq_left (by linarith)
    rw [hmax, hmin, max_eq_right hijR, min_eq_left hijR]
    push_cast; field_simp; ring
  · have hjiR : (j.1 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hji
    have hmax : max ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by
      push_cast; exact max_eq_left (by linarith)
    have hmin : min ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
      push_cast; exact min_eq_right (by linarith)
    rw [hmax, hmin, max_eq_left hjiR, min_eq_right hjiR]
    push_cast; field_simp; ring

/-- Entry `(i, m)` of `tridiagInv (m + 1)` expressed via `tridiagInv m` and `plcpSchurSigma m`. -/
theorem tridiagInv_right_step_ratio (m : ℕ) (hm : 0 < m) (i : Fin (m + 1)) :
    tridiagInv (m + 1) i ⟨m, Nat.lt_succ_self m⟩ =
      if _hi : i.1 = m then (1 : ℝ) / plcpSchurSigma m
      else (1 / plcpSchurSigma m) *
        tridiagInv m ⟨i.1, by omega⟩ ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
  rw [tridiagInv_apply, plcpSchurSigma_def]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  by_cases hi : i.1 = m
  · rw [dite_eq_left hi, hi, max_self, min_self]; push_cast; field_simp; ring
  · have him : i.1 ≤ m - 1 := by have := i.isLt; omega
    have himR : (i.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr him
    have him' : (i.1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    rw [dite_eq_right hi, tridiagInv_apply, max_eq_right him', min_eq_left him',
      max_eq_right himR, min_eq_left himR, Nat.cast_sub hm]
    push_cast; field_simp; ring

/-- Interior rank-1 Schur recurrence for `tridiagInv (m + 1)` under right expansion. -/
theorem tridiagInv_right_recurrence (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    tridiagInv (m + 1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
      tridiagInv m i j +
        tridiagInv m i ⟨m - 1, Nat.sub_lt hm one_pos⟩ *
          (tridiagInv m ⟨m - 1, Nat.sub_lt hm one_pos⟩ j / plcpSchurSigma m) := by
  rw [tridiagInv_apply, tridiagInv_apply, tridiagInv_apply, tridiagInv_apply, plcpSchurSigma_def]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have himR : (i.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hjmR : (j.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  change ((m + 1 : ℕ) - max (i.1 : ℝ) (j.1 : ℝ)) * (min (i.1 : ℝ) (j.1 : ℝ) + 1) /
      ((m + 1 : ℕ) + 1) =
    ((m : ℝ) - max (i.1 : ℝ) (j.1 : ℝ)) * (min (i.1 : ℝ) (j.1 : ℝ) + 1) / ((m : ℝ) + 1) +
      ((m : ℝ) - max (i.1 : ℝ) ((m - 1 : ℕ) : ℝ)) *
          (min (i.1 : ℝ) ((m - 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) *
        (((m : ℝ) - max ((m - 1 : ℕ) : ℝ) (j.1 : ℝ)) *
            (min ((m - 1 : ℕ) : ℝ) (j.1 : ℝ) + 1) / ((m : ℝ) + 1) /
          (((m : ℝ) + 2) / ((m : ℝ) + 1)))
  rw [max_eq_right himR, min_eq_left himR, max_eq_left hjmR, min_eq_right hjmR,
    Nat.cast_sub hm, Nat.cast_one]
  rcases le_total i.1 j.1 with hij | hji
  · have hijR : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
    rw [max_eq_right hijR, min_eq_left hijR]; push_cast; field_simp; ring
  · have hjiR : (j.1 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hji
    rw [max_eq_left hjiR, min_eq_right hjiR]; push_cast; field_simp; ring

/-- Schur-complement update of `z(0)` when expanding `[a, b]` to `[a - 1, b]` (`0 < a`):
for every index `i` in `[a, b]`, `z_{[a-1, b]}(0)_{i + 1} = z_{[a, b]}(0)_i + (M_{ξ, ξ}⁻¹)_{i, 0} *
z_{[a-1, b]}(0)_0` and `z_{[a-1, b]}(0)_0 = (z_{[a, b]}(0)_0 - q_{a - 1}) / σ`. -/
theorem plcpSchurLeft_entry {n a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin (b - a + 1)) :
    plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ =
        (plcpZeroDualSub a b hab hb x₀ ⟨0, by omega⟩ -
          (diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩) / plcpSchurSigma (b - a + 1) ∧
      plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨i.1 + 1, by omega⟩ =
        plcpZeroDualSub a b hab hb x₀ i +
          tridiagInv (b - a + 1) i ⟨0, by omega⟩ *
            plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ := by
  let m : ℕ := b - a + 1
  have hm : 0 < m := by omega
  have hm_succ : b - (a - 1) + 1 = m + 1 := by omega
  let e : Fin (b - (a - 1) + 1) ≃ Fin (m + 1) := finCongr hm_succ
  have he_sum : ∀ f : Fin (b - (a - 1) + 1) → ℝ,
      (∑ p : Fin (b - (a - 1) + 1), f p) =
        f ⟨0, by omega⟩ + ∑ q : Fin m, f ⟨q.1 + 1, by omega⟩ := fun f ↦ by
    rw [← e.symm.sum_comp, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun q _ ↦ ?_)
    · congr 1
    · congr 1
  have hq_shift : ∀ q : Fin m,
      (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb (a - 1) b (by omega) hb ⟨q.1 + 1, by omega⟩) =
        (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb q) := fun q ↦ by
    congr 1; ext; dsimp; omega
  have hz0 : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ =
      (plcpZeroDualSub a b hab hb x₀ ⟨0, by omega⟩ -
        (diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩) / plcpSchurSigma m := by
    rw [plcpZeroDualSub_entry_explicit, plcpZeroDualSub_entry_explicit, he_sum]
    have h0 : tridiagInv (b - (a - 1) + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 / plcpSchurSigma m := by
      have ht := tridiagInv_left_step_ratio m hm ⟨0, Nat.succ_pos m⟩
      rw [dite_eq_left rfl] at ht
      have hinv : tridiagInv (b - (a - 1) + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ =
          tridiagInv (m + 1) ⟨0, Nat.succ_pos m⟩ ⟨0, Nat.succ_pos m⟩ := by
        simp [tridiagInv_apply, hm_succ]
      rw [hinv, ht]
    have hq0 : plcpContigEmb (a - 1) b (by omega) hb ⟨0, by omega⟩ = ⟨a - 1, by omega⟩ := by
      ext; dsimp
    have hrest : ∀ q : Fin m,
        tridiagInv (b - (a - 1) + 1) ⟨0, by omega⟩ ⟨q.1 + 1, by omega⟩ *
            (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb (a - 1) b (by omega) hb ⟨q.1 + 1, by omega⟩) =
          (tridiagInv m ⟨0, hm⟩ q * (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb q)) /
            plcpSchurSigma m := fun q ↦ by
      have ht := tridiagInv_left_step_ratio m hm ⟨q.1 + 1, by omega⟩
      rw [dite_eq_right (Nat.succ_ne_zero q.1)] at ht
      have ht' : tridiagInv (m + 1) ⟨q.1 + 1, by omega⟩ ⟨0, Nat.succ_pos m⟩ =
          (1 / plcpSchurSigma m) * tridiagInv m q ⟨0, hm⟩ := by
        simpa [show q.1 + 1 - 1 = q.1 by omega] using ht
      have hsym : tridiagInv (b - (a - 1) + 1) ⟨0, by omega⟩ ⟨q.1 + 1, by omega⟩ =
          tridiagInv (m + 1) ⟨q.1 + 1, by omega⟩ ⟨0, Nat.succ_pos m⟩ := by
        rw [(isSymm_tridiagInv (b - (a - 1) + 1)).apply]; simp [tridiagInv_apply, hm_succ]
      have hsym' : tridiagInv m q ⟨0, hm⟩ = tridiagInv m ⟨0, hm⟩ q :=
        (isSymm_tridiagInv m).apply _ _
      rw [hsym, ht', hsym', hq_shift q]; ring
    rw [h0, hq0]; simp_rw [hrest, ← sum_div]; ring
  refine ⟨hz0, ?_⟩
  rw [plcpZeroDualSub_entry_explicit, plcpZeroDualSub_entry_explicit, he_sum, hz0,
    plcpZeroDualSub_entry_explicit]
  have h0 : tridiagInv (b - (a - 1) + 1) ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩ =
      (1 / plcpSchurSigma m) * tridiagInv m i ⟨0, hm⟩ := by
    have ht := tridiagInv_left_step_ratio m hm ⟨i.1 + 1, by omega⟩
    rw [dite_eq_right (Nat.succ_ne_zero i.1)] at ht
    have ht' : tridiagInv (m + 1) ⟨i.1 + 1, by omega⟩ ⟨0, Nat.succ_pos m⟩ =
        (1 / plcpSchurSigma m) * tridiagInv m i ⟨0, hm⟩ := by
      simpa [show i.1 + 1 - 1 = i.1 by omega] using ht
    have hinv : tridiagInv (b - (a - 1) + 1) ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩ =
        tridiagInv (m + 1) ⟨i.1 + 1, by omega⟩ ⟨0, Nat.succ_pos m⟩ := by
      simp [tridiagInv_apply, hm_succ]
    rw [hinv, ht']
  have hq0 : plcpContigEmb (a - 1) b (by omega) hb ⟨0, by omega⟩ = ⟨a - 1, by omega⟩ := by
    ext; dsimp
  have hrest : ∀ q : Fin m,
      tridiagInv (b - (a - 1) + 1) ⟨i.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ *
          (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb (a - 1) b (by omega) hb ⟨q.1 + 1, by omega⟩) =
        (tridiagInv m i q +
            tridiagInv m i ⟨0, hm⟩ * (tridiagInv m ⟨0, hm⟩ q / plcpSchurSigma m)) *
          (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb q) := fun q ↦ by
    have hr := tridiagInv_left_recurrence m hm i q
    have hinv : tridiagInv (b - (a - 1) + 1) ⟨i.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ =
        tridiagInv (m + 1) ⟨i.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ := by
      simp [tridiagInv_apply, hm_succ]
    rw [hinv, hr, hq_shift q]
  rw [h0, hq0]; simp_rw [hrest, add_mul, sum_add_distrib]
  have hmul : ∑ q : Fin m,
      (tridiagInv m i ⟨0, hm⟩ * (tridiagInv m ⟨0, hm⟩ q / plcpSchurSigma m)) *
        (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb q) =
      (tridiagInv m i ⟨0, hm⟩ / plcpSchurSigma m) *
        ∑ q : Fin m, tridiagInv m ⟨0, hm⟩ q *
          (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb q) := by
    rw [mul_sum]; exact sum_congr rfl fun q _ ↦ by ring
  rw [hmul]; ring

theorem plcpSchurLeft_a {n a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ =
      (plcpZeroDualSub a b hab hb x₀ ⟨0, by omega⟩ -
        (diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩) / plcpSchurSigma (b - a + 1) :=
  (plcpSchurLeft_entry ha hab hb x₀ ⟨0, by omega⟩).1

theorem plcpSchurLeft_k {n a b k : ℕ} (ha : 0 < a) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨k - 1 - (a - 1), by omega⟩ =
      plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨k - 1 - a, by omega⟩ +
        tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨0, by omega⟩ *
          plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ := by
  have h := (plcpSchurLeft_entry ha (hak.trans hkb) hb x₀ ⟨k - 1 - a, by omega⟩).2
  rwa [show (⟨k - 1 - a + 1, by omega⟩ : Fin (b - (a - 1) + 1)) =
      ⟨k - 1 - (a - 1), by omega⟩ by ext; dsimp; omega] at h

theorem plcpSchurLeft_b {n a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨b - (a - 1), by omega⟩ =
      plcpZeroDualSub a b hab hb x₀ ⟨b - a, by omega⟩ +
        tridiagInv (b - a + 1) ⟨b - a, by omega⟩ ⟨0, by omega⟩ *
          plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ := by
  have h := (plcpSchurLeft_entry ha hab hb x₀ ⟨b - a, by omega⟩).2
  rwa [show (⟨b - a + 1, by omega⟩ : Fin (b - (a - 1) + 1)) =
      ⟨b - (a - 1), by omega⟩ by ext; dsimp; omega] at h

/-- Schur-complement update of `z(0)` when expanding `[a, b]` to `[a, b + 1]` (`b + 1 < n - 1`). -/
theorem plcpSchurRight_entry {n a b : ℕ} (hab : a ≤ b) (hb1 : b + 1 < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin (b - a + 1)) :
    plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ =
        (plcpZeroDualSub a b hab (by omega) x₀ ⟨b - a, by omega⟩ -
          (diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩) / plcpSchurSigma (b - a + 1) ∧
      plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨i.1, by omega⟩ =
        plcpZeroDualSub a b hab (by omega) x₀ i +
          tridiagInv (b - a + 1) i ⟨b - a, by omega⟩ *
            plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ := by
  let m : ℕ := b - a + 1
  have hm : 0 < m := by omega
  have hm_succ : b + 1 - a + 1 = m + 1 := by omega
  let e : Fin (b + 1 - a + 1) ≃ Fin (m + 1) := finCongr hm_succ
  have he_sum : ∀ f : Fin (b + 1 - a + 1) → ℝ,
      (∑ p : Fin (b + 1 - a + 1), f p) =
        (∑ q : Fin m, f ⟨q.1, by omega⟩) + f ⟨m, by omega⟩ := fun f ↦ by
    rw [← e.symm.sum_comp, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (sum_congr rfl fun q _ ↦ ?_) ?_
    · congr 1
    · congr 1
  have hq_shift : ∀ q : Fin m,
      (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a (b + 1) (by omega) hb1 ⟨q.1, by omega⟩) =
        (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab (by omega) q) := fun _ ↦ rfl
  have hz_last : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ =
      (plcpZeroDualSub a b hab (by omega) x₀ ⟨b - a, by omega⟩ -
        (diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩) / plcpSchurSigma m := by
    rw [plcpZeroDualSub_entry_explicit, plcpZeroDualSub_entry_explicit, he_sum]
    have hlast : tridiagInv (b + 1 - a + 1) ⟨b + 1 - a, by omega⟩ ⟨m, by omega⟩ =
        1 / plcpSchurSigma m := by
      have ht := tridiagInv_right_step_ratio m hm ⟨m, Nat.lt_succ_self m⟩
      rw [dite_eq_left rfl] at ht
      have hinv : tridiagInv (b + 1 - a + 1) ⟨b + 1 - a, by omega⟩ ⟨m, by omega⟩ =
          tridiagInv (m + 1) ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ := by
        simp only [tridiagInv_apply, show b + 1 - a = m by dsimp [m]; omega]
      rw [hinv, ht]
    have hqm : plcpContigEmb a (b + 1) (by omega) hb1 ⟨m, by omega⟩ = ⟨b + 1, hb1⟩ := by
      ext; dsimp [m]; omega
    have hrest : ∀ q : Fin m,
        tridiagInv (b + 1 - a + 1) ⟨b + 1 - a, by omega⟩ ⟨q.1, by omega⟩ *
            (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a (b + 1) (by omega) hb1 ⟨q.1, by omega⟩) =
          (tridiagInv m ⟨b - a, by omega⟩ q *
            (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab (by omega) q)) / plcpSchurSigma m :=
        fun q ↦ by
      have ht := tridiagInv_right_step_ratio m hm ⟨q.1, by omega⟩
      rw [dite_eq_right (by dsimp; omega)] at ht
      have ht' : tridiagInv (m + 1) ⟨q.1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ =
          (1 / plcpSchurSigma m) * tridiagInv m q ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
        simpa using ht
      have hsym : tridiagInv (b + 1 - a + 1) ⟨b + 1 - a, by omega⟩ ⟨q.1, by omega⟩ =
          tridiagInv (m + 1) ⟨q.1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ := by
        rw [(isSymm_tridiagInv (b + 1 - a + 1)).apply]
        simp only [tridiagInv_apply, show b + 1 - a = m by dsimp [m]; omega]
      have hsym' : tridiagInv m q ⟨m - 1, Nat.sub_lt hm one_pos⟩ =
          tridiagInv m ⟨b - a, by omega⟩ q := by
        rw [(isSymm_tridiagInv m).apply]; simp [m]
      rw [hsym, ht', hsym', hq_shift q]; ring
    rw [hlast, hqm]; simp_rw [hrest, ← sum_div]; ring
  refine ⟨hz_last, ?_⟩
  rw [plcpZeroDualSub_entry_explicit, plcpZeroDualSub_entry_explicit, he_sum, hz_last,
    plcpZeroDualSub_entry_explicit]
  have hlast : tridiagInv (b + 1 - a + 1) ⟨i.1, by omega⟩ ⟨m, by omega⟩ =
      (1 / plcpSchurSigma m) * tridiagInv m i ⟨b - a, by omega⟩ := by
    have ht := tridiagInv_right_step_ratio m hm ⟨i.1, by omega⟩
    rw [dite_eq_right (by dsimp [m]; omega)] at ht
    have ht' : tridiagInv (m + 1) ⟨i.1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ =
        (1 / plcpSchurSigma m) * tridiagInv m i ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
      simpa using ht
    have hm1 : (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m) = ⟨b - a, by omega⟩ := by
      ext; dsimp [m]
    have hinv : tridiagInv (b + 1 - a + 1) ⟨i.1, by omega⟩ ⟨m, by omega⟩ =
        tridiagInv (m + 1) ⟨i.1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ := by
      simp [tridiagInv_apply, hm_succ]
    rw [hinv, ht', hm1]
  have hqm : plcpContigEmb a (b + 1) (by omega) hb1 ⟨m, by omega⟩ = ⟨b + 1, hb1⟩ := by
    ext; dsimp [m]; omega
  have hrest : ∀ q : Fin m,
      tridiagInv (b + 1 - a + 1) ⟨i.1, by omega⟩ ⟨q.1, by omega⟩ *
          (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a (b + 1) (by omega) hb1 ⟨q.1, by omega⟩) =
        (tridiagInv m i q +
            tridiagInv m i ⟨b - a, by omega⟩ *
              (tridiagInv m ⟨b - a, by omega⟩ q / plcpSchurSigma m)) *
          (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab (by omega) q) := fun q ↦ by
    have hr := tridiagInv_right_recurrence m hm i q
    have hm1 : (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m) = ⟨b - a, by omega⟩ := by
      ext; dsimp [m]
    have hinv : tridiagInv (b + 1 - a + 1) ⟨i.1, by omega⟩ ⟨q.1, by omega⟩ =
        tridiagInv (m + 1) ⟨i.1, by omega⟩ ⟨q.1, by omega⟩ := by
      simp [tridiagInv_apply, hm_succ]
    rw [hm1] at hr; rw [hinv, hr, hq_shift q]
  rw [hlast, hqm]; simp_rw [hrest, add_mul, sum_add_distrib]
  have hmul : ∑ q : Fin m,
      (tridiagInv m i ⟨b - a, by omega⟩ * (tridiagInv m ⟨b - a, by omega⟩ q / plcpSchurSigma m)) *
        (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab (by omega) q) =
      (tridiagInv m i ⟨b - a, by omega⟩ / plcpSchurSigma m) *
        ∑ q : Fin m, tridiagInv m ⟨b - a, by omega⟩ q *
          (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab (by omega) q) := by
    rw [mul_sum]; exact sum_congr rfl fun q _ ↦ by ring
  rw [hmul]; ring

theorem plcpSchurRight_a {n a b : ℕ} (hab : a ≤ b) (hb1 : b + 1 < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨0, by omega⟩ =
      plcpZeroDualSub a b hab (by omega) x₀ ⟨0, by omega⟩ +
        tridiagInv (b - a + 1) ⟨0, by omega⟩ ⟨b - a, by omega⟩ *
          plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ :=
  (plcpSchurRight_entry hab hb1 x₀ ⟨0, by omega⟩).2

theorem plcpSchurRight_k {n a b k : ℕ} (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb1 : b + 1 < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨k - 1 - a, by omega⟩ =
      plcpZeroDualSub a b (hak.trans hkb) (by omega) x₀ ⟨k - 1 - a, by omega⟩ +
        tridiagInv (b - a + 1) ⟨k - 1 - a, by omega⟩ ⟨b - a, by omega⟩ *
          plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ :=
  (plcpSchurRight_entry (hak.trans hkb) hb1 x₀ ⟨k - 1 - a, by omega⟩).2

theorem plcpSchurRight_b {n a b : ℕ} (hab : a ≤ b) (hb1 : b + 1 < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ =
      (plcpZeroDualSub a b hab (by omega) x₀ ⟨b - a, by omega⟩ -
        (diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩) / plcpSchurSigma (b - a + 1) :=
  (plcpSchurRight_entry hab hb1 x₀ ⟨0, by omega⟩).1

end PivotingMechanics

end Papers.arxiv_2310_07224
