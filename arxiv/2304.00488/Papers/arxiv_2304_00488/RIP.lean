module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.ConstrainedMin
public import Papers.arxiv_2304_00488.SaddleAlgorithm
public import Papers.arxiv_2304_00488.RIPSetting
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

/-!
# Algorithm 1 under Orthogonal and Restricted Isometry Designs

This module formalizes the analysis of Algorithm 1 in the orthogonal design special case and under
`RIPSetting` (`Sections/intuition.tex` and `Appendix/appendix.tex` Section D.2) of Scott Pesme and
Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v1`).

## Main declarations

- `quadLoss_eq_of_orthogonal`, `quadGrad_eq_of_orthogonal`,
  `orthogonal_isScaledRestrictedIsometry`, `s2sState_orthogonal_strict`: exact trajectory and
  stopping time in the orthogonal special case $X^\top X / n = I_d$.
- `s2s_rip_props`, `s2s_rip_pos`: repaired characterization `app:cor:RIP` for general signs
  (without `GeneralPosition X`) and its positive-entry specialization, proving
  `s2sNumSteps X y = r`, exact supports, coordinate bounds `|β_k i - β⋆ i| ≤ 5 tε ‖β⋆‖`, and
  jump-time intervals `t_k ∈ [(|β⋆_{k-1}| + 5 tε ‖β⋆‖)⁻¹, (|β⋆_{k-1}| - 5 tε ‖β⋆‖)⁻¹]`.
- `ripCounterexampleSetting`, `erratum_rip_interval_empty_counterexample`: concrete
  `n = d = r = 2` `RIPSetting` witness showing that the printed upper endpoint
  `β⋆₂ + ε ‖β⋆‖` for `β₁[1]` in `Sections/intuition.tex` makes the interval empty.

## Source correspondence

- `Sections/intuition.tex` (`app:cor:RIP`) and `Appendix/appendix.tex` §D.2 (`app:subsec:RIP`):
  `s2sState_orthogonal_strict`, `s2s_rip_props`, `s2s_rip_pos`.

## Formalization Notes

In `Sections/intuition.tex` (`app:cor:RIP`, `arXiv:2304.00488v1`), the coordinate interval for
`β₁[1]` is printed as `[β⋆₁ - ε ‖β⋆‖, β⋆₂ + ε ‖β⋆‖]`, which has `β⋆₂` instead of `β⋆₁` at the
upper endpoint and is empty whenever `β⋆₂ + ε ‖β⋆‖ < β⋆₁ - ε ‖β⋆‖`
(`erratum_rip_interval_empty_counterexample`). Moreover, the proof in `Appendix/appendix.tex`
treats `β⋆_i > 0` and writes "general case" informally; `s2s_rip_props` proves the statement for
arbitrary signs of nonzero `β⋆` coordinates.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00488

open Filter Finset Matrix Metric Set Topology Real
open scoped BigOperators InnerProductSpace

/-! ### 1. Orthogonal Design Special Case (`Xᵀ X / n = I_d`) -/

section OrthogonalCase

/-- In the orthogonal setting `(n : ℝ)⁻¹ • (Xᵀ * X) = 1`, the quadratic loss reduces to
`(1 / 2) ‖β - β⋆‖²`. -/
theorem quadLoss_eq_of_orthogonal {n d : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {βstar : EuclideanSpace ℝ (Fin d)}
    (horth : (n : ℝ)⁻¹ • (Xᵀ * X) = 1)
    (hy : ∀ i : Fin n, y i = ⟪βstar, matrixRow X i⟫_ℝ)
    (β : EuclideanSpace ℝ (Fin d)) :
    quadLoss X y β = (2 : ℝ)⁻¹ * ‖β - βstar‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have h1 : ∀ i : Fin n, ⟪β, matrixRow X i⟫_ℝ - y i = ∑ j : Fin d, X i j * (β - βstar) j :=
    fun i ↦ by rw [hy i, ← inner_sub_left, inner_matrixRow_eq]
  have hgram : ∀ j l : Fin d,
      ∑ i : Fin n, X i j * X i l = (n : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) j l := fun j l ↦ by
    have hjl := congrFun (congrFun horth j) l
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul] at hjl
    rw [← hjl, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hexpand : ∑ i : Fin n, (∑ j : Fin d, X i j * (β - βstar) j) ^ 2 =
      ∑ j : Fin d, ∑ l : Fin d, (∑ i : Fin n, X i j * X i l) *
        ((β - βstar) j * (β - βstar) l) := by
    calc ∑ i : Fin n, (∑ j : Fin d, X i j * (β - βstar) j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin d, ∑ l : Fin d,
            (X i j * (β - βstar) j) * (X i l * (β - βstar) l) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j : Fin d, ∑ i : Fin n, ∑ l : Fin d,
            (X i j * (β - βstar) j) * (X i l * (β - βstar) l) := Finset.sum_comm
      _ = ∑ j : Fin d, ∑ l : Fin d, ∑ i : Fin n,
            (X i j * X i l) * ((β - βstar) j * (β - βstar) l) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin d, ∑ l : Fin d, (∑ i : Fin n, X i j * X i l) *
            ((β - βstar) j * (β - βstar) l) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
  have hsum : ∑ i : Fin n, (⟪β, matrixRow X i⟫_ℝ - y i) ^ 2 = (n : ℝ) * ‖β - βstar‖ ^ 2 := by
    simp_rw [h1]
    rw [hexpand, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    simp_rw [hgram]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [sq]
    · intro l _ hlj; simp [Matrix.one_apply_ne hlj.symm]
    · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
  rw [quadLoss_def, hsum]
  field_simp [hn_pos.ne']

/-- In the orthogonal setting `(n : ℝ)⁻¹ • (Xᵀ * X) = 1`, the quadratic gradient reduces to
`β - β⋆`. -/
theorem quadGrad_eq_of_orthogonal {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {βstar : EuclideanSpace ℝ (Fin d)}
    (horth : (n : ℝ)⁻¹ • (Xᵀ * X) = 1)
    (hy : ∀ i : Fin n, y i = ⟪βstar, matrixRow X i⟫_ℝ)
    (β : EuclideanSpace ℝ (Fin d)) :
    quadGrad X y β = β - βstar := by
  ext j
  rw [quadGrad_apply, PiLp.sub_apply]
  have h1 : ∀ i : Fin n, ⟪β, matrixRow X i⟫_ℝ - y i = ∑ l : Fin d, X i l * (β l - βstar l) :=
    fun i ↦ by rw [hy i, ← inner_sub_left, inner_matrixRow_eq]; rfl
  simp_rw [h1]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ∑ l : Fin d, X i l * (β l - βstar l)
      = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ l : Fin d, X i j * (X i l * (β l - βstar l)) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ l : Fin d, (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (X i l * (β l - βstar l)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j l * (β l - βstar l) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hjl := congrFun (congrFun horth j) l
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul] at hjl
        rw [show ∑ i : Fin n, X i j * (X i l * (β l - βstar l)) =
            (∑ i : Fin n, X i j * X i l) * (β l - βstar l) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring, ← mul_assoc, hjl]
    _ = β j - βstar j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Matrix.one_apply_ne hlj.symm]
        · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem

/-- Any orthogonal design `(n : ℝ)⁻¹ • (Xᵀ * X) = 1` satisfies scaled RIP of every order `s` with
distortion `0`. -/
theorem orthogonal_isScaledRestrictedIsometry {n d : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} (horth : (n : ℝ)⁻¹ • (Xᵀ * X) = 1) (s : ℕ) :
    X.IsScaledRestrictedIsometry (n : ℝ) s 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  let W : Matrix (Fin n) (Fin d) ℝ := (Real.sqrt (n : ℝ))⁻¹ • X
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext j l
    have hjl := congrFun (congrFun horth j) l
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul] at hjl ⊢
    have hinv : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
    have hterm : ∀ i : Fin n,
        (Real.sqrt (n : ℝ))⁻¹ * X i j * ((Real.sqrt (n : ℝ))⁻¹ * X i l) =
          (n : ℝ)⁻¹ * (X i j * X i l) := fun i ↦ by
      calc (Real.sqrt (n : ℝ))⁻¹ * X i j * ((Real.sqrt (n : ℝ))⁻¹ * X i l)
          = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * (X i j * X i l) := by ring
        _ = (n : ℝ)⁻¹ * (X i j * X i l) := by rw [hinv]
    simp_rw [hterm, ← Finset.mul_sum]
    exact hjl
  have hX_rip := (hW.isRestrictedIsometry s le_rfl).isScaledRestrictedIsometry_smul hsq_pos.ne'
  have hXW : Real.sqrt (n : ℝ) • W = X := by
    ext i j
    simp only [W, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
  rw [hXW, Real.sq_sqrt hn_pos.le] at hX_rip
  exact hX_rip

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

private lemma orthogonal_s2s_step {n d r k : ℕ} (hn : 0 < n) (hrd : r ≤ d) (hk : k < r)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {βstar : EuclideanSpace ℝ (Fin d)} (horth : (n : ℝ)⁻¹ • (Xᵀ * X) = 1)
    (hy : ∀ i : Fin n, y i = ⟪βstar, matrixRow X i⟫_ℝ)
    (hstrict : ∀ i j : Fin d, (i : ℕ) < r → i < j → |βstar j| < |βstar i|)
    (hsupp : ∀ i : Fin d, (r ≤ (i : ℕ) ↔ βstar i = 0))
    (ih_β : (s2sState X y k).β = prefixVec k βstar)
    (ih_tpos : ∀ hk1 : 1 ≤ k, (s2sState X y k).t = (|βstar ⟨k - 1, by omega⟩|)⁻¹)
    (ih_slt : ∀ j : Fin d, (j : ℕ) < k → (s2sState X y k).s j = Real.sign (βstar j))
    (ih_sge : ∀ j : Fin d, k ≤ (j : ℕ) → (s2sState X y k).s j = (s2sState X y k).t * βstar j) :
    (s2sState X y (k + 1)).β = prefixVec (k + 1) βstar ∧
      (s2sState X y (k + 1)).t = (|βstar ⟨k, lt_of_lt_of_le hk hrd⟩|)⁻¹ ∧
      (∀ j : Fin d, (j : ℕ) < k + 1 → (s2sState X y (k + 1)).s j = Real.sign (βstar j)) ∧
      (∀ j : Fin d, k + 1 ≤ (j : ℕ) →
        (s2sState X y (k + 1)).s j = (s2sState X y (k + 1)).t * βstar j) := by
  have _ := ih_tpos
  have hA0 :=
    (orthogonal_isScaledRestrictedIsometry hn horth (2 * r)).isRestrictedIsometry_inv_sqrt
  have hbeta_ne : ∀ i : Fin d, (i : ℕ) < r → βstar i ≠ 0 := fun i hi h0 ↦ by
    have := (hsupp i).2 h0; omega
  set st := s2sState X y k
  let kFin : Fin d := ⟨k, lt_of_lt_of_le hk hrd⟩
  have hgrad_eq : quadGrad X y st.β = prefixVec k βstar - βstar := by
    rw [ih_β, quadGrad_eq_of_orthogonal horth hy]
  have hgrad_k : quadGrad X y st.β kFin = -βstar kFin := by
    rw [hgrad_eq, PiLp.sub_apply, prefixVec_apply, ite_eq_right (by dsimp [kFin]; omega), zero_sub]
  have hk_ne : βstar kFin ≠ 0 := hbeta_ne kFin hk
  have hgrad_ne : quadGrad X y st.β ≠ 0 := fun h0 ↦
    hk_ne (neg_eq_zero.1 (hgrad_k ▸ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v kFin) h0))
  have hhit_j : ∀ j ∈ activeSet X y st.β,
      coordHitTime (quadGrad X y st.β j) (st.s j) = (|βstar j|)⁻¹ - st.t := fun j hj ↦ by
    rw [mem_activeSet_iff, hgrad_eq, PiLp.sub_apply, prefixVec_apply] at hj
    have hj_ge : k ≤ (j : ℕ) := by by_contra hlt; push Not at hlt; simp [hlt] at hj
    have hj_ne : βstar j ≠ 0 := fun h0 ↦ by
      rw [ite_eq_right (not_lt.2 hj_ge), h0, zero_sub, neg_zero] at hj; exact hj rfl
    have hgj : quadGrad X y st.β j = -βstar j := by
      rw [hgrad_eq, PiLp.sub_apply, prefixVec_apply, ite_eq_right (not_lt.2 hj_ge), zero_sub]
    rw [coordHitTime_def, hgj, ih_sge j hj_ge, abs_neg,
      show Real.sign (-βstar j) * (st.t * βstar j) = -(st.t * |βstar j|) by
        rw [Real.sign_neg, neg_mul, mul_left_comm, sign_mul_self_eq_abs],
      ← sub_eq_add_neg]
    field_simp [abs_ne_zero.2 hj_ne]
  have hact_k : kFin ∈ activeSet X y st.β :=
    (mem_activeSet_iff X y st.β kFin).2 (by rw [hgrad_k]; exact neg_ne_zero.2 hk_ne)
  have hΔ_eq : stepGap X y st.β st.s = (|βstar kFin|)⁻¹ - st.t := by
    refine le_antisymm ((stepGap_le_coordHitTime X y st.β st.s
      (by rw [hgrad_k]; exact neg_ne_zero.2 hk_ne)).trans_eq (hhit_j kFin hact_k)) ?_
    rw [stepGap_def, dite_eq_left ⟨kFin, hact_k⟩]
    refine Finset.le_inf' _ _ fun j hj ↦ ?_
    rw [hhit_j j hj]
    rcases eq_or_ne j kFin with rfl | hjk
    · exact le_rfl
    · rw [mem_activeSet_iff, hgrad_eq, PiLp.sub_apply, prefixVec_apply] at hj
      have hj_ge : k ≤ (j : ℕ) := by by_contra hlt; push Not at hlt; simp [hlt] at hj
      have hjb_ne : βstar j ≠ 0 := by simpa [ite_eq_right (not_lt.2 hj_ge)] using hj
      have hinv := (inv_le_inv₀ (abs_pos.2 hk_ne) (abs_pos.2 hjb_ne)).2
        (hstrict kFin j hk (lt_of_le_of_ne hj_ge hjk.symm)).le
      linarith
  have hsucc := s2sState_succ X y k
  dsimp only at hsucc
  rw [ite_eq_right hgrad_ne] at hsucc
  set Δ := stepGap X y st.β st.s
  set s' := st.s - Δ • quadGrad X y st.β
  have ht' : st.t + Δ = (|βstar kFin|)⁻¹ := by
    rw [hΔ_eq]; ring
  have hs'_lt : ∀ j : Fin d, (j : ℕ) < k + 1 → s' j = Real.sign (βstar j) := fun j hj ↦ by
    change st.s j - Δ * quadGrad X y st.β j = _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj_lt | hj_eq
    · have hgj0 : quadGrad X y st.β j = 0 := by
        rw [hgrad_eq, PiLp.sub_apply, prefixVec_apply, ite_eq_left hj_lt, sub_self]
      rw [hgj0, mul_zero, sub_zero]; exact ih_slt j hj_lt
    · have hjk : j = kFin := Fin.ext hj_eq
      subst hjk
      have hΔ_hit : Δ = coordHitTime (quadGrad X y st.β kFin) (st.s kFin) := by
        rw [hΔ_eq, hhit_j kFin hact_k]
      rw [hΔ_hit, sub_coordHitTime_mul_eq (by rw [hgrad_k]; exact neg_ne_zero.2 hk_ne),
        hgrad_k, Real.sign_neg, neg_neg]
  have hs'_ge : ∀ j : Fin d, k + 1 ≤ (j : ℕ) → s' j = (|βstar kFin|)⁻¹ * βstar j := fun j hj ↦ by
    change st.s j - Δ * quadGrad X y st.β j = _
    have hgj : quadGrad X y st.β j = -βstar j := by
      rw [hgrad_eq, PiLp.sub_apply, prefixVec_apply, ite_eq_right (by omega), zero_sub]
    rw [ih_sge j (by omega), hgj, show Δ = (|βstar kFin|)⁻¹ - st.t from hΔ_eq]; ring
  have hs'_Ioo : ∀ j : Fin d, k + 1 ≤ (j : ℕ) → s' j ∈ Ioo (-1 : ℝ) 1 := fun j hj ↦ by
    rw [hs'_ge j hj]
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 (abs_pos.2 hk_ne)),
      inv_mul_lt_iff₀ (abs_pos.2 hk_ne), mul_one]
    exact hstrict kFin j hk (by change k < (j : ℕ); omega)
  have hequicorr : equicorrSet s' = prefixSet d (k + 1) := by
    ext j; rw [mem_equicorrSet_iff, mem_prefixSet_iff]
    by_cases hj : (j : ℕ) < k + 1
    · refine iff_of_true ?_ hj
      rw [hs'_lt j hj]
      rcases Real.sign_apply_eq_of_ne_zero (βstar j) (hbeta_ne j (lt_of_lt_of_le hj hk)) with
        hm1 | h1
      · exact Or.inr hm1
      · exact Or.inl h1
    · exact iff_of_false (by
        have hIoo := hs'_Ioo j (Nat.le_of_not_lt hj)
        rintro (h1 | hm1) <;> linarith [hIoo.1, hIoo.2]) hj
  have hli : LinearIndependent ℝ (fun j : equicorrSet s' ↦ matrixCol X j) :=
    linearIndependent_matrixCol_of_isRestrictedIsometry hn hA0 (by norm_num)
      (by rw [hequicorr]; exact (card_prefixSet_of_le (by omega)).le.trans (by omega))
  have hβ'_mem : prefixVec (k + 1) βstar ∈ algConstraintSet s' := by
    rw [mem_algConstraintSet_iff]
    intro j
    by_cases hj : (j : ℕ) < k + 1
    · have hne := hbeta_ne j (lt_of_lt_of_le hj hk)
      rw [hs'_lt j hj, prefixVec_apply, ite_eq_left hj]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [Real.sign_of_neg hneg]
        exact ⟨fun h ↦ by norm_num at h, fun _ ↦ hneg.le, fun _ h ↦ by norm_num at h⟩
      · rw [Real.sign_of_pos hpos]
        exact ⟨fun _ ↦ hpos.le, fun h ↦ by norm_num at h, fun h _ ↦ by norm_num at h⟩
    · have hIoo := hs'_Ioo j (Nat.le_of_not_lt hj)
      rw [prefixVec_apply, ite_eq_right hj]
      exact ⟨fun h1 ↦ absurd h1 hIoo.2.ne, fun hm1 ↦ absurd hm1 hIoo.1.ne', fun _ _ ↦ rfl⟩
  have hβ'_min : IsMinOn (quadLoss X y) (algConstraintSet s') (prefixVec (k + 1) βstar) := by
    refine ((isMinOn_algConstraintSet_iff_kkt X y s' (prefixVec (k + 1) βstar)).2
      ⟨hβ'_mem, fun j ↦ ?_⟩).2
    have hgj : quadGrad X y (prefixVec (k + 1) βstar) j =
        if (j : ℕ) < k + 1 then 0 else -βstar j := by
      rw [quadGrad_eq_of_orthogonal horth hy, PiLp.sub_apply, prefixVec_apply]
      split_ifs <;> ring
    rw [hgj]
    by_cases hj : (j : ℕ) < k + 1
    · simp [hj]
    · have hIoo := hs'_Ioo j (Nat.le_of_not_lt hj)
      simp only [hj, ↓reduceIte, prefixVec_apply]
      exact ⟨fun h1 ↦ absurd h1 hIoo.2.ne, fun hm1 ↦ absurd hm1 hIoo.1.ne',
        fun h0 ↦ absurd rfl h0⟩
  have hst_eq : s2sState X y (k + 1) = ⟨(|βstar kFin|)⁻¹, prefixVec (k + 1) βstar, s'⟩ := by
    rw [hsucc, ht', (eq_constrainedQuadMin_of_isMinOn X y hli hβ'_mem hβ'_min).symm]
  rw [hst_eq]
  exact ⟨rfl, rfl, hs'_lt, fun j hj ↦ hs'_ge j hj⟩

/-- Exact closed-form trajectory of Algorithm 1 in the orthogonal setting
`(n : ℝ)⁻¹ • (Xᵀ * X) = 1` (`Appendix/appendix.tex:387-388`): Algorithm 1 terminates in `r`
steps with `t_k = |β⋆_{k-1}|⁻¹` and `β_k = (β⋆_0, …, β⋆_{k-1}, 0, …, 0)`. -/
theorem s2sState_orthogonal_strict {n d r : ℕ} (hn : 0 < n) (hrd : r ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {βstar : EuclideanSpace ℝ (Fin d)} (horth : (n : ℝ)⁻¹ • (Xᵀ * X) = 1)
    (hy : ∀ i : Fin n, y i = ⟪βstar, matrixRow X i⟫_ℝ)
    (hstrict : ∀ i j : Fin d, (i : ℕ) < r → i < j → |βstar j| < |βstar i|)
    (hsupp : ∀ i : Fin d, (r ≤ (i : ℕ) ↔ βstar i = 0)) :
    s2sNumSteps X y = r ∧
      (∀ k (hk1 : 1 ≤ k) (hkr : k ≤ r),
        (s2sState X y k).t = (|βstar ⟨k - 1, by omega⟩|)⁻¹) ∧
      (∀ k ≤ r,
        (s2sState X y k).β = WithLp.toLp 2 fun j : Fin d ↦ if (j : ℕ) < k then βstar j else 0) ∧
      (s2sState X y r).β = βstar ∧
      (∀ k ≥ r, s2sState X y k = s2sState X y r) := by
  have hinv : ∀ k (hk : k ≤ r),
      (s2sState X y k).β = prefixVec k βstar ∧
      (∀ hk1 : 1 ≤ k, (s2sState X y k).t = (|βstar ⟨k - 1, by omega⟩|)⁻¹) ∧
      (∀ j : Fin d, (j : ℕ) < k → (s2sState X y k).s j = Real.sign (βstar j)) ∧
      (∀ j : Fin d, k ≤ (j : ℕ) → (s2sState X y k).s j = (s2sState X y k).t * βstar j) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [s2sState_zero], fun h1 ↦ by omega,
        fun j hj ↦ by omega, fun j _ ↦ by simp [s2sState_zero]⟩
    | succ k ih =>
      rcases ih (Nat.le_of_lt hk) with ⟨iβ, it1, islt, isge⟩
      have hs := orthogonal_s2s_step hn hrd hk horth hy hstrict hsupp iβ it1 islt isge
      exact ⟨hs.1, fun _ ↦ hs.2.1, hs.2.2.1, hs.2.2.2⟩
  have hβr : (s2sState X y r).β = βstar := by
    rw [(hinv r le_rfl).1]
    exact prefixVec_eq_self_of_le fun j hj ↦ (hsupp j).1 hj
  have hgrad_r : quadGrad X y (s2sState X y r).β = 0 := by
    rw [hβr, quadGrad_eq_of_orthogonal horth hy, sub_self]
  have hgrad_lt : ∀ k < r, quadGrad X y (s2sState X y k).β ≠ 0 := fun k hk h0 ↦ by
    have hk_eq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨k, lt_of_lt_of_le hk hrd⟩) h0
    rw [(hinv k hk.le).1, quadGrad_eq_of_orthogonal horth hy, PiLp.sub_apply,
      prefixVec_apply, ite_eq_right (by dsimp; omega), zero_sub,
      PiLp.zero_apply, neg_eq_zero] at hk_eq
    have hge := (hsupp ⟨k, lt_of_lt_of_le hk hrd⟩).2 hk_eq
    dsimp at hge
    omega
  have hstab : ∀ k ≥ r, s2sState X y k = s2sState X y r := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [s2sState_succ]; dsimp only; rw [ih, ite_eq_left hgrad_r]
  refine ⟨s2sNumSteps_eq_of_first_zero hgrad_r hgrad_lt,
    fun k hk1 hkr ↦ (hinv k hkr).2.1 hk1, fun k hk ↦ ?_, hβr, hstab⟩
  rw [(hinv k hk).1, prefixVec_def]

end OrthogonalCase

/-! ### 2. Proposition 7 (`app:cor:RIP`): General Signs and Positive Specialization -/

private structure RIPStepInv (S : RIPSetting) (k : ℕ) : Prop where
  t_nonneg : 0 ≤ (s2sState S.X S.y k).t
  s_lt : ∀ j : Fin S.d, (j : ℕ) < k → (s2sState S.X S.y k).s j = Real.sign (S.βstar j)
  s_ge : ∀ j : Fin S.d, k ≤ (j : ℕ) →
    (s2sState S.X S.y k).s j ∈
      Icc ((s2sState S.X S.y k).t * S.βstar j -
          (s2sState S.X S.y k).t * (S.eps * ‖S.βstar‖))
        ((s2sState S.X S.y k).t * S.βstar j +
          (s2sState S.X S.y k).t * (S.eps * ‖S.βstar‖))
  t_mul_lt : ∀ j : Fin S.d, k ≤ (j : ℕ) →
    (s2sState S.X S.y k).t * (|S.βstar j| + S.eps * ‖S.βstar‖) < 1
  t_Icc : ∀ hk1 : 1 ≤ k, ∀ hkr : k ≤ S.r,
    (s2sState S.X S.y k).t ∈
      Icc ((|S.βstar ⟨k - 1, by have := S.hrd; omega⟩| + S.eps * ‖S.βstar‖)⁻¹)
        ((|S.βstar ⟨k - 1, by have := S.hrd; omega⟩| - S.eps * ‖S.βstar‖)⁻¹)
  beta_supp : ∀ j : Fin S.d, k ≤ (j : ℕ) → (s2sState S.X S.y k).β j = 0
  beta_norm : ‖(s2sState S.X S.y k).β - prefixVec k S.βstar‖ ≤ 2 * S.tε * ‖S.βstar‖
  beta_mem : (s2sState S.X S.y k).β ∈ algConstraintSet (s2sState S.X S.y k).s
  beta_min : IsMinOn (quadLoss S.X S.y) (algConstraintSet (s2sState S.X S.y k).s)
    (s2sState S.X S.y k).β
  grad_lt : ∀ j : Fin S.d, (j : ℕ) < k → quadGrad S.X S.y (s2sState S.X S.y k).β j = 0

private lemma rip_step_gap_and_s (S : RIPSetting) {k : ℕ} (hk : k < S.r)
    (ih : RIPStepInv S k) :
    let st := s2sState S.X S.y k
    let kFin : Fin S.d := ⟨k, lt_of_lt_of_le hk S.hrd⟩
    let δ := S.eps * ‖S.βstar‖
    let Δ := stepGap S.X S.y st.β st.s
    let s' := st.s - Δ • quadGrad S.X S.y st.β
    quadGrad S.X S.y st.β ≠ 0 ∧
      0 < Δ ∧
      st.t + Δ ∈ Icc ((|S.βstar kFin| + δ)⁻¹) ((|S.βstar kFin| - δ)⁻¹) ∧
      (∀ j : Fin S.d, (j : ℕ) < k + 1 → s' j = Real.sign (S.βstar j)) ∧
      (∀ j : Fin S.d, k + 1 ≤ (j : ℕ) →
        s' j ∈ Icc ((st.t + Δ) * S.βstar j - (st.t + Δ) * δ)
          ((st.t + Δ) * S.βstar j + (st.t + Δ) * δ)) ∧
      (∀ j : Fin S.d, k + 1 ≤ (j : ℕ) → (st.t + Δ) * (|S.βstar j| + δ) < 1) ∧
      (∀ j : Fin S.d, k + 1 ≤ (j : ℕ) → s' j ∈ Ioo (-1 : ℝ) 1) := by
  set st := s2sState S.X S.y k
  let kFin : Fin S.d := ⟨k, lt_of_lt_of_le hk S.hrd⟩
  let δ := S.eps * ‖S.βstar‖
  have hδ_nn : 0 ≤ δ := mul_nonneg S.eps_nonneg (norm_nonneg _)
  have h2t_le_eps : 2 * S.tε * ‖S.βstar‖ ≤ δ := by
    change 2 * S.tε * ‖S.βstar‖ ≤ 5 * S.tε * ‖S.βstar‖
    nlinarith [S.tε_nonneg, norm_nonneg S.βstar]
  have hsupp_k : ∀ j ∉ prefixSet S.d k, st.β j = 0 := fun j hj ↦
    ih.beta_supp j (by rw [mem_prefixSet_iff, not_lt] at hj; exact hj)
  have hgrad_b : ∀ j : Fin S.d, k ≤ (j : ℕ) → |-quadGrad S.X S.y st.β j - S.βstar j| ≤ δ :=
    fun j hj ↦ (rip_grad_coord_sub_le S hk hsupp_k ih.beta_norm hj).trans h2t_le_eps
  have hgk_b := hgrad_b kFin (le_rfl : k ≤ (kFin : ℕ))
  have ha_gt : 2 * δ < |S.βstar kFin| := S.two_eps_norm_lt_abs_of_lt_r (i := kFin) hk
  have had_pos : 0 < |S.βstar kFin| - δ := by linarith
  have had_sum_pos : 0 < |S.βstar kFin| + δ := by linarith
  have hgk_lb : |S.βstar kFin| - δ ≤ |quadGrad S.X S.y st.β kFin| := by
    have h1 := abs_sub_abs_le_abs_sub (S.βstar kFin) (-quadGrad S.X S.y st.β kFin)
    rw [abs_sub_comm, abs_neg] at h1; linarith
  have hgk_ub : |quadGrad S.X S.y st.β kFin| ≤ |S.βstar kFin| + δ := by
    have h1 := abs_sub_abs_le_abs_sub (-quadGrad S.X S.y st.β kFin) (S.βstar kFin)
    rw [abs_neg] at h1; linarith
  have hgk_ne : quadGrad S.X S.y st.β kFin ≠ 0 := by rw [← abs_pos]; linarith
  have hgrad_ne : quadGrad S.X S.y st.β ≠ 0 := fun h0 ↦
    hgk_ne (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin S.d) ↦ v kFin) h0)
  have hsign_gk : -Real.sign (quadGrad S.X S.y st.β kFin) = Real.sign (S.βstar kFin) := by
    rcases lt_or_gt_of_ne (S.betaStar_ne_zero_of_lt_r (i := kFin) hk) with hneg | hpos
    · have hgt0 : 0 < quadGrad S.X S.y st.β kFin := by
        rw [abs_of_neg hneg] at ha_gt; linarith [(abs_le.1 hgk_b).2]
      rw [Real.sign_of_neg hneg, Real.sign_of_pos hgt0]
    · have hlt0 : quadGrad S.X S.y st.β kFin < 0 := by
        rw [abs_of_pos hpos] at ha_gt; linarith [(abs_le.1 hgk_b).1]
      rw [Real.sign_of_pos hpos, Real.sign_of_neg hlt0]; norm_num
  have hnum_b :
      1 - st.t * (|S.βstar kFin| + δ) ≤
          1 + Real.sign (quadGrad S.X S.y st.β kFin) * st.s kFin ∧
        1 + Real.sign (quadGrad S.X S.y st.β kFin) * st.s kFin ≤
          1 - st.t * (|S.βstar kFin| - δ) := by
    have hsign_eq : Real.sign (quadGrad S.X S.y st.β kFin) = -Real.sign (S.βstar kFin) :=
      neg_eq_iff_eq_neg.mp hsign_gk
    rw [hsign_eq, neg_mul]
    have hsk := ih.s_ge kFin (le_rfl : k ≤ (kFin : ℕ))
    rcases lt_or_gt_of_ne (S.betaStar_ne_zero_of_lt_r (i := kFin) hk) with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; constructor <;> linarith [hsk.1, hsk.2]
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; constructor <;> linarith [hsk.1, hsk.2]
  have hnum_pos : 0 < 1 - st.t * (|S.βstar kFin| + δ) := by
    linarith [ih.t_mul_lt kFin (le_rfl : k ≤ (kFin : ℕ))]
  have hhit_lb : (|S.βstar kFin| + δ)⁻¹ - st.t ≤
      coordHitTime (quadGrad S.X S.y st.β kFin) (st.s kFin) := by
    rw [coordHitTime_def]
    have h1 : (1 - st.t * (|S.βstar kFin| + δ)) / (|S.βstar kFin| + δ) ≤
        (1 + Real.sign (quadGrad S.X S.y st.β kFin) * st.s kFin) /
          |quadGrad S.X S.y st.β kFin| := by
      calc (1 - st.t * (|S.βstar kFin| + δ)) / (|S.βstar kFin| + δ)
          ≤ (1 - st.t * (|S.βstar kFin| + δ)) / |quadGrad S.X S.y st.β kFin| :=
            div_le_div_of_nonneg_left hnum_pos.le (abs_pos.2 hgk_ne) hgk_ub
        _ ≤ (1 + Real.sign (quadGrad S.X S.y st.β kFin) * st.s kFin) /
              |quadGrad S.X S.y st.β kFin| :=
            div_le_div_of_nonneg_right hnum_b.1 (abs_nonneg _)
    have heq : (1 - st.t * (|S.βstar kFin| + δ)) / (|S.βstar kFin| + δ) =
        (|S.βstar kFin| + δ)⁻¹ - st.t := by field_simp [had_sum_pos.ne']
    linarith
  have hhit_ub : coordHitTime (quadGrad S.X S.y st.β kFin) (st.s kFin) ≤
      (|S.βstar kFin| - δ)⁻¹ - st.t := by
    rw [coordHitTime_def]
    have hup : 0 ≤ 1 - st.t * (|S.βstar kFin| - δ) := by
      have : st.t * (|S.βstar kFin| - δ) ≤ st.t * (|S.βstar kFin| + δ) := by
        nlinarith [ih.t_nonneg]
      linarith
    have h1 : (1 + Real.sign (quadGrad S.X S.y st.β kFin) * st.s kFin) /
          |quadGrad S.X S.y st.β kFin| ≤
        (1 - st.t * (|S.βstar kFin| - δ)) / (|S.βstar kFin| - δ) := by
      calc (1 + Real.sign (quadGrad S.X S.y st.β kFin) * st.s kFin) /
            |quadGrad S.X S.y st.β kFin|
          ≤ (1 - st.t * (|S.βstar kFin| - δ)) / |quadGrad S.X S.y st.β kFin| :=
            div_le_div_of_nonneg_right hnum_b.2 (abs_nonneg _)
        _ ≤ (1 - st.t * (|S.βstar kFin| - δ)) / (|S.βstar kFin| - δ) :=
            div_le_div_of_nonneg_left hup had_pos hgk_lb
    have heq : (1 - st.t * (|S.βstar kFin| - δ)) / (|S.βstar kFin| - δ) =
        (|S.βstar kFin| - δ)⁻¹ - st.t := by field_simp [had_pos.ne']
    linarith
  have hΔ_eq : stepGap S.X S.y st.β st.s =
      coordHitTime (quadGrad S.X S.y st.β kFin) (st.s kFin) := by
    have hact_k : kFin ∈ activeSet S.X S.y st.β := (mem_activeSet_iff S.X S.y st.β kFin).2 hgk_ne
    refine le_antisymm (stepGap_le_coordHitTime S.X S.y st.β st.s hgk_ne) ?_
    rw [stepGap_def, dite_eq_left ⟨kFin, hact_k⟩]
    refine Finset.le_inf' _ _ fun j hj ↦ ?_
    rcases eq_or_ne j kFin with rfl | hjk
    · exact le_rfl
    · have hj_ne : quadGrad S.X S.y st.β j ≠ 0 := (mem_activeSet_iff S.X S.y st.β j).1 hj
      have hj_ge : k ≤ (j : ℕ) := by
        by_contra hlt; push Not at hlt; exact hj_ne (ih.grad_lt j hlt)
      have hgj_ub : |quadGrad S.X S.y st.β j| ≤ |S.βstar j| + δ := by
        have h1 := abs_sub_abs_le_abs_sub (-quadGrad S.X S.y st.β j) (S.βstar j)
        rw [abs_neg] at h1; linarith [hgrad_b j hj_ge]
      have hgj_pos : 0 < |quadGrad S.X S.y st.β j| := abs_pos.2 hj_ne
      have hbd_pos : 0 < |S.βstar j| + δ := lt_of_lt_of_le hgj_pos hgj_ub
      have hsj_abs : |st.s j| ≤ st.t * (|S.βstar j| + δ) := by
        have hsj := ih.s_ge j hj_ge
        have hle := mul_le_mul_of_nonneg_left (le_abs_self (S.βstar j)) ih.t_nonneg
        have hge : -(st.t * |S.βstar j|) ≤ st.t * S.βstar j := by
          simpa [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le (S.βstar j)) ih.t_nonneg
        exact abs_le.2 ⟨by linarith [hsj.1], by linarith [hsj.2]⟩
      have hsign_s : -(st.t * (|S.βstar j| + δ)) ≤
          Real.sign (quadGrad S.X S.y st.β j) * st.s j := by
        have hsg : |Real.sign (quadGrad S.X S.y st.β j)| = 1 := by
          rcases Real.sign_apply_eq_of_ne_zero (quadGrad S.X S.y st.β j) hj_ne with h | h <;>
            rw [h] <;> norm_num
        have h1 : |Real.sign (quadGrad S.X S.y st.β j) * st.s j| ≤ st.t * (|S.βstar j| + δ) := by
          rw [abs_mul, hsg, one_mul]
          exact hsj_abs
        linarith [(abs_le.1 h1).1]
      have hhit_j_lb : (|S.βstar j| + δ)⁻¹ - st.t ≤
          coordHitTime (quadGrad S.X S.y st.β j) (st.s j) := by
        rw [coordHitTime_def]
        have hnum_j : 1 - st.t * (|S.βstar j| + δ) ≤
            1 + Real.sign (quadGrad S.X S.y st.β j) * st.s j := by linarith
        have h1 : (1 - st.t * (|S.βstar j| + δ)) / (|S.βstar j| + δ) ≤
            (1 + Real.sign (quadGrad S.X S.y st.β j) * st.s j) /
              |quadGrad S.X S.y st.β j| := by
          calc (1 - st.t * (|S.βstar j| + δ)) / (|S.βstar j| + δ)
              ≤ (1 - st.t * (|S.βstar j| + δ)) / |quadGrad S.X S.y st.β j| :=
                div_le_div_of_nonneg_left (by linarith [ih.t_mul_lt j hj_ge]) hgj_pos hgj_ub
            _ ≤ (1 + Real.sign (quadGrad S.X S.y st.β j) * st.s j) /
                  |quadGrad S.X S.y st.β j| :=
                div_le_div_of_nonneg_right hnum_j (abs_nonneg _)
        have heq : (1 - st.t * (|S.βstar j| + δ)) / (|S.βstar j| + δ) =
            (|S.βstar j| + δ)⁻¹ - st.t := by field_simp [hbd_pos.ne']
        linarith
      have hinv_lt : (|S.βstar kFin| - δ)⁻¹ < (|S.βstar j| + δ)⁻¹ :=
        inv_strictAnti₀ hbd_pos (by
          linarith [S.two_eps_norm_lt_abs_sub_of_lt (i := kFin) (j := j) hk
            (Fin.mk_lt_mk.2 (show k < (j : ℕ) by
              exact lt_of_le_of_ne hj_ge (fun h ↦ hjk (Fin.ext h.symm))))])
      linarith
  set Δ := stepGap S.X S.y st.β st.s
  set s' := st.s - Δ • quadGrad S.X S.y st.β
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_eq, coordHitTime_def]
    exact div_pos (by linarith) (abs_pos.2 hgk_ne)
  have ht'_Icc : st.t + Δ ∈ Icc ((|S.βstar kFin| + δ)⁻¹) ((|S.βstar kFin| - δ)⁻¹) :=
    ⟨by linarith [hhit_lb, hΔ_eq], by linarith [hhit_ub, hΔ_eq]⟩
  have hs'_lt : ∀ j : Fin S.d, (j : ℕ) < k + 1 → s' j = Real.sign (S.βstar j) := fun j hj ↦ by
    change st.s j - Δ * quadGrad S.X S.y st.β j = _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj_lt | hj_eq
    · rw [ih.grad_lt j hj_lt, mul_zero, sub_zero]; exact ih.s_lt j hj_lt
    · have hjk : j = kFin := Fin.ext hj_eq
      subst hjk
      have hΔ_hit : Δ = coordHitTime (quadGrad S.X S.y st.β kFin) (st.s kFin) := hΔ_eq
      rw [hΔ_hit, sub_coordHitTime_mul_eq hgk_ne, hsign_gk]
  have hs'_ge : ∀ j : Fin S.d, k + 1 ≤ (j : ℕ) →
      s' j ∈ Icc ((st.t + Δ) * S.βstar j - (st.t + Δ) * δ)
        ((st.t + Δ) * S.βstar j + (st.t + Δ) * δ) := fun j hj ↦ by
    change st.s j - Δ * quadGrad S.X S.y st.β j ∈ _
    have hsj := ih.s_ge j (by omega)
    have hgj := abs_le.1 (hgrad_b j (by omega))
    have hl : Δ * (S.βstar j - δ) ≤ Δ * (-quadGrad S.X S.y st.β j) :=
      mul_le_mul_of_nonneg_left (by linarith [hgj.1]) hΔ_pos.le
    have hu : Δ * (-quadGrad S.X S.y st.β j) ≤ Δ * (S.βstar j + δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hgj.2]) hΔ_pos.le
    constructor <;> linarith [hsj.1, hsj.2]
  have ht'_mul : ∀ j : Fin S.d, k + 1 ≤ (j : ℕ) → (st.t + Δ) * (|S.βstar j| + δ) < 1 :=
    fun j hj ↦ by
    have hgap_lt : |S.βstar j| + δ < |S.βstar kFin| - δ := by
      linarith [S.two_eps_norm_lt_abs_sub_of_lt (i := kFin) (j := j) hk
        (Fin.mk_lt_mk.2 (show k < (j : ℕ) by omega))]
    calc (st.t + Δ) * (|S.βstar j| + δ)
        ≤ (|S.βstar kFin| - δ)⁻¹ * (|S.βstar j| + δ) :=
          mul_le_mul_of_nonneg_right ht'_Icc.2 (add_nonneg (abs_nonneg _) hδ_nn)
      _ < (|S.βstar kFin| - δ)⁻¹ * (|S.βstar kFin| - δ) :=
          mul_lt_mul_of_pos_left hgap_lt (inv_pos.2 had_pos)
      _ = 1 := inv_mul_cancel₀ had_pos.ne'
  have hs'_Ioo : ∀ j : Fin S.d, k + 1 ≤ (j : ℕ) → s' j ∈ Ioo (-1 : ℝ) 1 := fun j hj ↦ by
    have hsj := hs'_ge j hj
    have htm := ht'_mul j hj
    have ht'_nn := add_nonneg ih.t_nonneg hΔ_pos.le
    have hle : (st.t + Δ) * S.βstar j ≤ (st.t + Δ) * |S.βstar j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht'_nn
    have hge : -((st.t + Δ) * |S.βstar j|) ≤ (st.t + Δ) * S.βstar j := by
      simpa [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le (S.βstar j)) ht'_nn
    exact ⟨by linarith [hsj.1], by linarith [hsj.2]⟩
  exact ⟨hgrad_ne, hΔ_pos, ht'_Icc, hs'_lt, hs'_ge, ht'_mul, hs'_Ioo⟩

private lemma rip_step_beta (S : RIPSetting) {k : ℕ} (hk : k < S.r)
    {s' : EuclideanSpace ℝ (Fin S.d)}
    (hs'_lt : ∀ j : Fin S.d, (j : ℕ) < k + 1 → s' j = Real.sign (S.βstar j))
    (hs'_Ioo : ∀ j : Fin S.d, k + 1 ≤ (j : ℕ) → s' j ∈ Ioo (-1 : ℝ) 1) :
    let β' := constrainedQuadMin S.X S.y s'
    (∀ j : Fin S.d, k + 1 ≤ (j : ℕ) → β' j = 0) ∧
      ‖β' - prefixVec (k + 1) S.βstar‖ ≤ 2 * S.tε * ‖S.βstar‖ ∧
      β' ∈ algConstraintSet s' ∧
      IsMinOn (quadLoss S.X S.y) (algConstraintSet s') β' ∧
      (∀ j : Fin S.d, (j : ℕ) < k + 1 → quadGrad S.X S.y β' j = 0) := by
  let A : Matrix (Fin S.n) (Fin S.d) ℝ := (Real.sqrt (S.n : ℝ))⁻¹ • S.X
  have hA : A.IsRestrictedIsometry (2 * S.r) S.tε := S.hrip.isRestrictedIsometry_inv_sqrt
  have htε_lt1 : S.tε < 1 := lt_trans S.tε_lt_half (by norm_num)
  let δ := S.eps * ‖S.βstar‖
  have h2t_le_eps : 2 * S.tε * ‖S.βstar‖ ≤ δ := by
    change 2 * S.tε * ‖S.βstar‖ ≤ 5 * S.tε * ‖S.βstar‖
    nlinarith [S.tε_nonneg, norm_nonneg S.βstar]
  have hequicorr : equicorrSet s' = prefixSet S.d (k + 1) := by
    ext j; rw [mem_equicorrSet_iff, mem_prefixSet_iff]
    by_cases hj : (j : ℕ) < k + 1
    · refine iff_of_true ?_ hj
      rw [hs'_lt j hj]
      rcases Real.sign_apply_eq_of_ne_zero (S.βstar j)
          (S.betaStar_ne_zero_of_lt_r (lt_of_lt_of_le hj hk)) with hm1 | h1
      · exact Or.inr hm1
      · exact Or.inl h1
    · exact iff_of_false (by
        have hIoo := hs'_Ioo j (Nat.le_of_not_lt hj)
        rintro (h1 | hm1) <;> linarith [hIoo.1, hIoo.2]) hj
  have hJ_card : (prefixSet S.d (k + 1)).card ≤ 2 * S.r :=
    (card_prefixSet_of_le (Nat.succ_le_of_lt hk |>.trans S.hrd)).le.trans (by omega)
  have hli : LinearIndependent ℝ (fun j : equicorrSet s' ↦ matrixCol S.X j) :=
    linearIndependent_matrixCol_of_isRestrictedIsometry S.hn hA htε_lt1
      (by rw [hequicorr]; exact hJ_card)
  obtain ⟨βsub, hβsub_supp, hβsub_grad⟩ := exists_subspace_quadMin S.hn S.y hA htε_lt1 hJ_card
  have hβsub_norm : ‖βsub - prefixVec (k + 1) S.βstar‖ ≤ 2 * S.tε * ‖S.βstar‖ :=
    rip_subspace_sol_norm_le_two S hk hβsub_supp hβsub_grad
  have hβsub_mem : βsub ∈ algConstraintSet s' := by
    rw [mem_algConstraintSet_iff]
    intro j
    by_cases hj : (j : ℕ) < k + 1
    · have hcoord_diff : |βsub j - S.βstar j| ≤ δ := by
        rw [show βsub j - S.βstar j = (βsub - prefixVec (k + 1) S.βstar) j by
          rw [PiLp.sub_apply, prefixVec_apply, ite_eq_left hj]]
        exact (abs_apply_le_norm _ j).trans (hβsub_norm.trans h2t_le_eps)
      have h2δ := S.two_eps_norm_lt_abs_of_lt_r (lt_of_lt_of_le hj hk)
      rw [hs'_lt j hj]
      rcases lt_or_gt_of_ne (S.betaStar_ne_zero_of_lt_r (lt_of_lt_of_le hj hk)) with hneg | hpos
      · rw [Real.sign_of_neg hneg]; rw [abs_of_neg hneg] at h2δ
        exact ⟨fun h ↦ by norm_num at h, fun _ ↦ by linarith [(abs_le.1 hcoord_diff).2],
          fun _ h ↦ by norm_num at h⟩
      · rw [Real.sign_of_pos hpos]; rw [abs_of_pos hpos] at h2δ
        exact ⟨fun _ ↦ by linarith [(abs_le.1 hcoord_diff).1], fun h ↦ by norm_num at h,
          fun h _ ↦ by norm_num at h⟩
    · have hIoo := hs'_Ioo j (Nat.le_of_not_lt hj)
      rw [hβsub_supp j (by rw [mem_prefixSet_iff]; omega)]
      exact ⟨fun h1 ↦ absurd h1 hIoo.2.ne, fun hm1 ↦ absurd hm1 hIoo.1.ne', fun _ _ ↦ rfl⟩
  have hβsub_min : IsMinOn (quadLoss S.X S.y) (algConstraintSet s') βsub := by
    refine ((isMinOn_algConstraintSet_iff_kkt S.X S.y s' βsub).2 ⟨hβsub_mem, fun j ↦ ?_⟩).2
    by_cases hj : (j : ℕ) < k + 1
    · have hgj := hβsub_grad j ((mem_prefixSet_iff _ _ _).2 hj)
      exact ⟨fun _ ↦ hgj.ge, fun _ ↦ hgj.le, fun _ ↦ hgj⟩
    · have hIoo := hs'_Ioo j (Nat.le_of_not_lt hj)
      have hbj0 : βsub j = 0 := hβsub_supp j (by rw [mem_prefixSet_iff]; omega)
      exact ⟨fun h1 ↦ absurd h1 hIoo.2.ne, fun hm1 ↦ absurd hm1 hIoo.1.ne',
        fun hne ↦ absurd hbj0 hne⟩
  rw [← eq_constrainedQuadMin_of_isMinOn S.X S.y hli hβsub_mem hβsub_min]
  exact ⟨fun j hj ↦ hβsub_supp j (by rw [mem_prefixSet_iff]; omega), hβsub_norm, hβsub_mem,
    hβsub_min, fun j hj ↦ hβsub_grad j ((mem_prefixSet_iff _ _ _).2 hj)⟩

private lemma s2sState_rip_inv (S : RIPSetting) : ∀ k ≤ S.r, RIPStepInv S k := by
  intro k hk
  induction k with
  | zero =>
    have hmin0 : IsMinOn (quadLoss S.X S.y) (algConstraintSet (0 : EuclideanSpace ℝ (Fin S.d)))
        0 := fun β hβ ↦ by
      have hb0 : β = 0 := by
        ext j; exact ((mem_algConstraintSet_iff 0 β).1 hβ j).2.2 (by norm_num) (by norm_num)
      rw [hb0]; exact le_rfl
    refine ⟨le_rfl, fun j hj ↦ by omega, fun j _ ↦ ?_, fun j _ ↦ ?_, fun h1 ↦ by omega,
      fun j _ ↦ rfl, ?_, zero_mem_algConstraintSet 0, hmin0, fun j hj ↦ by omega⟩
    · simp only [s2sState_zero, PiLp.zero_apply, zero_mul, sub_self, add_zero, Set.mem_Icc]
      exact ⟨le_rfl, le_rfl⟩
    · simp only [s2sState_zero, zero_mul, zero_lt_one]
    · simp only [s2sState_zero, prefixVec_zero, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) S.tε_nonneg) (norm_nonneg _)
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk)
    obtain ⟨hgrad_ne, hΔ_pos, ht'_Icc, hs'_lt, hs'_ge, ht'_mul, hs'_Ioo⟩ :=
      rip_step_gap_and_s S hk ihk
    obtain ⟨hβsupp, hβnorm, hβmem, hβmin, hβgrad⟩ := rip_step_beta S hk hs'_lt hs'_Ioo
    have hsucc := s2sState_succ S.X S.y k
    dsimp only at hsucc
    rw [ite_eq_right hgrad_ne] at hsucc
    refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsucc]
    · exact add_nonneg ihk.t_nonneg hΔ_pos.le
    · exact hs'_lt
    · exact hs'_ge
    · exact ht'_mul
    · exact ht'_Icc
    · exact hβsupp
    · exact hβnorm
    · exact hβmem
    · exact hβmin
    · exact hβgrad

/-- **Proposition 7 (`app:cor:RIP`, Repaired & General Signs)**: under `RIPSetting` (with no
`GeneralPosition` hypothesis required), Algorithm 1 terminates in exactly `S.r` steps at
`S.βstar`, maintaining linearly independent equicorrelation columns, exact prefix supports,
coordinate estimates `|β_k i - β⋆ i| ≤ 5 tε ‖β⋆‖`, strict sign matching, and jump-time bounds
`t_k ∈ [(|β⋆_{k-1}| + 5 tε ‖β⋆‖)⁻¹, (|β⋆_{k-1}| - 5 tε ‖β⋆‖)⁻¹]`. -/
theorem s2s_rip_props (S : RIPSetting) :
    s2sNumSteps S.X S.y = S.r ∧
      (s2sState S.X S.y S.r).β = S.βstar ∧
      quadGrad S.X S.y (s2sState S.X S.y S.r).β = 0 ∧
      (∀ k ≥ S.r, s2sState S.X S.y k = s2sState S.X S.y S.r) ∧
      (∀ k ≤ S.r, equicorrSet (s2sState S.X S.y k).s = prefixSet S.d k) ∧
      (∀ k : ℕ,
        LinearIndependent ℝ (fun j : equicorrSet (s2sState S.X S.y k).s ↦ matrixCol S.X j)) ∧
      (∀ k ≤ S.r,
        (∀ j : Fin S.d, k ≤ (j : ℕ) → (s2sState S.X S.y k).β j = 0) ∧
        ‖(s2sState S.X S.y k).β - prefixVec k S.βstar‖ ≤ 2 * S.tε * ‖S.βstar‖ ∧
        ∀ i : Fin S.d, (i : ℕ) < k →
          |(s2sState S.X S.y k).β i - S.βstar i| ≤ S.eps * ‖S.βstar‖ ∧
          Real.sign ((s2sState S.X S.y k).β i) = Real.sign (S.βstar i)) ∧
      (∀ k < S.r,
        quadGrad S.X S.y (s2sState S.X S.y k).β ≠ 0 ∧
        (∀ j : Fin S.d, (j : ℕ) < k → quadGrad S.X S.y (s2sState S.X S.y k).β j = 0) ∧
        (∀ j : Fin S.d, k ≤ (j : ℕ) →
          |-(quadGrad S.X S.y (s2sState S.X S.y k).β j) - S.βstar j| ≤ S.eps * ‖S.βstar‖)) ∧
      (∀ k (hk1 : 1 ≤ k) (hkr : k ≤ S.r),
        (s2sState S.X S.y k).t ∈
          Icc ((|S.βstar ⟨k - 1, by have := S.hrd; omega⟩| + S.eps * ‖S.βstar‖)⁻¹)
            ((|S.βstar ⟨k - 1, by have := S.hrd; omega⟩| - S.eps * ‖S.βstar‖)⁻¹) ∧
        (s2sState S.X S.y k).s ⟨k - 1, by have := S.hrd; omega⟩ =
          Real.sign (S.βstar ⟨k - 1, by have := S.hrd; omega⟩)) := by
  have hinv := s2sState_rip_inv S
  have h2t_le_eps : 2 * S.tε * ‖S.βstar‖ ≤ S.eps * ‖S.βstar‖ := by
    rw [RIPSetting.eps_def]; nlinarith [S.tε_nonneg, norm_nonneg S.βstar]
  have hβr_eq : (s2sState S.X S.y S.r).β = S.βstar := by
    have hr := hinv S.r le_rfl
    have hnorm := rip_subspace_sol_norm_le S le_rfl
      (fun j hj ↦ hr.beta_supp j (by simpa using hj))
      (fun j hj ↦ hr.grad_lt j (by simpa using hj))
    rw [prefixVec_eq_self_of_le fun j hj ↦ (S.hsupp j).1 hj, sub_self, norm_zero, mul_zero]
      at hnorm
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm (norm_nonneg _)))
  have hgrad_r : quadGrad S.X S.y (s2sState S.X S.y S.r).β = 0 := by
    rw [hβr_eq]; exact S.quadGrad_betaStar
  have hgrad_lt : ∀ k < S.r, quadGrad S.X S.y (s2sState S.X S.y k).β ≠ 0 := fun k hk h0 ↦ by
    have hk_inv := hinv k hk.le
    let kFin : Fin S.d := ⟨k, lt_of_lt_of_le hk S.hrd⟩
    have hgb := (rip_grad_coord_sub_le S hk
      (fun j hj ↦ hk_inv.beta_supp j (by simpa using hj))
      hk_inv.beta_norm (j := kFin) (le_rfl : k ≤ (kFin : ℕ))).trans h2t_le_eps
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin S.d) ↦ v kFin) h0
    rw [PiLp.zero_apply] at hval
    rw [hval, neg_zero, zero_sub, abs_neg] at hgb
    linarith [S.two_eps_norm_lt_abs_of_lt_r (i := kFin) hk,
      mul_nonneg S.eps_nonneg (norm_nonneg S.βstar)]
  have hstab : ∀ k ≥ S.r, s2sState S.X S.y k = s2sState S.X S.y S.r := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [s2sState_succ]; dsimp only; rw [ih, ite_eq_left hgrad_r]
  have hequi : ∀ k ≤ S.r, equicorrSet (s2sState S.X S.y k).s = prefixSet S.d k := fun k hk ↦ by
    have hk_inv := hinv k hk
    ext j; rw [mem_equicorrSet_iff, mem_prefixSet_iff]
    by_cases hj : (j : ℕ) < k
    · refine iff_of_true ?_ hj
      rw [hk_inv.s_lt j hj]
      rcases Real.sign_apply_eq_of_ne_zero (S.βstar j)
          (S.betaStar_ne_zero_of_lt_r (lt_of_lt_of_le hj hk)) with hm1 | h1
      · exact Or.inr hm1
      · exact Or.inl h1
    · refine iff_of_false ?_ hj
      have hj_ge : k ≤ (j : ℕ) := Nat.le_of_not_lt hj
      have hsj := hk_inv.s_ge j hj_ge
      have htm := hk_inv.t_mul_lt j hj_ge
      have hlt : -1 < (s2sState S.X S.y k).s j ∧ (s2sState S.X S.y k).s j < 1 := by
        have hle := mul_le_mul_of_nonneg_left (le_abs_self (S.βstar j)) hk_inv.t_nonneg
        have hge : -((s2sState S.X S.y k).t * |S.βstar j|) ≤
            (s2sState S.X S.y k).t * S.βstar j := by
          simpa [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le (S.βstar j)) hk_inv.t_nonneg
        exact ⟨by linarith [hsj.1], by linarith [hsj.2]⟩
      rintro (h1' | hm1') <;> linarith [hlt.1, hlt.2]
  have hli_all : ∀ k : ℕ,
      LinearIndependent ℝ (fun j : equicorrSet (s2sState S.X S.y k).s ↦ matrixCol S.X j) := by
    let A : Matrix (Fin S.n) (Fin S.d) ℝ := (Real.sqrt (S.n : ℝ))⁻¹ • S.X
    have hA := S.hrip.isRestrictedIsometry_inv_sqrt
    have htε_lt1 : S.tε < 1 := lt_trans S.tε_lt_half (by norm_num)
    intro k
    by_cases hk : k ≤ S.r
    · refine linearIndependent_matrixCol_of_isRestrictedIsometry S.hn hA htε_lt1 ?_
      rw [hequi k hk]; exact (card_prefixSet_of_le (hk.trans S.hrd)).le.trans (by omega)
    · rw [hstab k (Nat.le_of_not_ge hk)]
      refine linearIndependent_matrixCol_of_isRestrictedIsometry S.hn hA htε_lt1 ?_
      rw [hequi S.r le_rfl]; exact (card_prefixSet_of_le S.hrd).le.trans (by omega)
  refine ⟨s2sNumSteps_eq_of_first_zero hgrad_r hgrad_lt, hβr_eq, hgrad_r, hstab, hequi,
    hli_all, ?_, ?_, ?_⟩
  · intro k hk
    have hk_inv := hinv k hk
    refine ⟨hk_inv.beta_supp, hk_inv.beta_norm, fun i hi ↦ ?_⟩
    have hdiff : |(s2sState S.X S.y k).β i - S.βstar i| ≤ S.eps * ‖S.βstar‖ := by
      rw [show (s2sState S.X S.y k).β i - S.βstar i =
          ((s2sState S.X S.y k).β - prefixVec k S.βstar) i by
        rw [PiLp.sub_apply, prefixVec_apply, ite_eq_left hi]]
      exact (abs_apply_le_norm _ i).trans (hk_inv.beta_norm.trans h2t_le_eps)
    refine ⟨hdiff, ?_⟩
    have h2δ := S.two_eps_norm_lt_abs_of_lt_r (lt_of_lt_of_le hi hk)
    rcases lt_or_gt_of_ne (S.betaStar_ne_zero_of_lt_r (lt_of_lt_of_le hi hk)) with hneg | hpos
    · rw [abs_of_neg hneg] at h2δ
      rw [Real.sign_of_neg hneg, Real.sign_of_neg (by linarith [(abs_le.1 hdiff).2])]
    · rw [abs_of_pos hpos] at h2δ
      rw [Real.sign_of_pos hpos, Real.sign_of_pos (by linarith [(abs_le.1 hdiff).1])]
  · intro k hk
    have hk_inv := hinv k hk.le
    refine ⟨hgrad_lt k hk, hk_inv.grad_lt, fun j hj ↦ ?_⟩
    exact (rip_grad_coord_sub_le S hk (fun i hi ↦ hk_inv.beta_supp i (by simpa using hi))
      hk_inv.beta_norm hj).trans h2t_le_eps
  · intro k hk1 hkr
    exact ⟨(hinv k hkr).t_Icc hk1 hkr,
      (hinv k hkr).s_lt ⟨k - 1, by have := S.hrd; omega⟩ (by dsimp; omega)⟩

/-- Specialization of `s2s_rip_props` when all active entries `β⋆_i` (`i < r`) are strictly
positive (`Appendix/appendix.tex:420`), giving the repaired coordinate intervals
`β_k[i] ∈ [β⋆_i - ε ‖β⋆‖, β⋆_i + ε ‖β⋆‖]`. -/
theorem s2s_rip_pos (S : RIPSetting) (hpos : ∀ i : Fin S.d, (i : ℕ) < S.r → 0 < S.βstar i) :
    s2sNumSteps S.X S.y = S.r ∧
      (s2sState S.X S.y S.r).β = S.βstar ∧
      (∀ k ≤ S.r, ∀ i : Fin S.d, (i : ℕ) < k →
        (s2sState S.X S.y k).β i ∈
          Icc (S.βstar i - S.eps * ‖S.βstar‖) (S.βstar i + S.eps * ‖S.βstar‖)) ∧
      (∀ k ≤ S.r, ∀ i : Fin S.d, k ≤ (i : ℕ) → (s2sState S.X S.y k).β i = 0) ∧
      (∀ k (hk1 : 1 ≤ k) (hkr : k ≤ S.r),
        (s2sState S.X S.y k).t ∈
          Icc ((S.βstar ⟨k - 1, by have := S.hrd; omega⟩ + S.eps * ‖S.βstar‖)⁻¹)
            ((S.βstar ⟨k - 1, by have := S.hrd; omega⟩ - S.eps * ‖S.βstar‖)⁻¹) ∧
        (s2sState S.X S.y k).s ⟨k - 1, by have := S.hrd; omega⟩ = 1) := by
  have hp := s2s_rip_props S
  refine ⟨hp.1, hp.2.1, fun k hk i hi ↦ ?_, fun k hk ↦ (hp.2.2.2.2.2.2.1 k hk).1,
    fun k hk1 hkr ↦ ?_⟩
  · have hdiff := ((hp.2.2.2.2.2.2.1 k hk).2.2 i hi).1
    exact (abs_sub_le_iff.1 hdiff).elim fun h1 h2 ↦ ⟨by linarith, by linarith⟩
  · obtain ⟨ht, hs⟩ := hp.2.2.2.2.2.2.2.2 k hk1 hkr
    have hpi : 0 < S.βstar ⟨k - 1, by have := S.hrd; omega⟩ :=
      hpos ⟨k - 1, by have := S.hrd; omega⟩ (by dsimp; omega)
    rw [abs_of_pos hpi] at ht
    rw [Real.sign_of_pos hpi] at hs
    exact ⟨ht, hs⟩

/-! ### 3. Erratum Counterexample for `Sections/intuition.tex` (`app:cor:RIP`) -/

/-- Counterexample feature matrix `X = √2 · I₂` for `app:cor:RIP`. -/
def ripCounterexampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Counterexample sparse target `β⋆ = (10, 1)` for `app:cor:RIP`. -/
def ripCounterexampleBetaStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10, 1]

/-- Counterexample observation vector `y = (10√2, √2)` for `app:cor:RIP`. -/
def ripCounterexampleY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10 * Real.sqrt 2, Real.sqrt 2]

/-- Explicit `n = d = r = 2` instance of `RIPSetting` with `X = √2 · I₂`, `β⋆ = (10, 1)`, and
`tε = 0.005` (`ε = 0.025`). -/
def ripCounterexampleSetting : RIPSetting where
  n := 2
  d := 2
  r := 2
  hn := by norm_num
  hrd := le_rfl
  X := ripCounterexampleMatrix
  y := ripCounterexampleY
  βstar := ripCounterexampleBetaStar
  hy := fun i ↦ by
    fin_cases i <;>
      · dsimp [ripCounterexampleY, ripCounterexampleBetaStar, ripCounterexampleMatrix]
        rw [inner_matrixRow_eq, Fin.sum_univ_two]
        simp [mul_comm]
  tε := 0.005
  hrip := by
    have horth : ((2 : ℕ) : ℝ)⁻¹ •
        (ripCounterexampleMatrixᵀ * ripCounterexampleMatrix) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        · dsimp [ripCounterexampleMatrix]
          simp [Matrix.mul_apply, Fin.sum_univ_two, Real.mul_self_sqrt]
    exact (orthogonal_isScaledRestrictedIsometry (by norm_num) horth 4).mono le_rfl (by norm_num)
  htε_lt := by
    have hlt : (1.41 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  hordered := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · dsimp [ripCounterexampleBetaStar]; norm_num
    · exfalso; exact absurd hij (by decide)
    · exact le_rfl
  hsupp := fun i ↦ by
    fin_cases i <;>
      · dsimp [ripCounterexampleBetaStar]
        constructor <;> intro h <;> norm_num at h
  hgap := by
    have hnorm : ‖ripCounterexampleBetaStar‖ = Real.sqrt 101 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      dsimp [ripCounterexampleBetaStar]; norm_num
    have hgap_eq : gapVal ripCounterexampleBetaStar 2 = 1 := by
      rw [gapVal_eq_min_pair (d := 2) (r := 2) ripCounterexampleBetaStar
        (by norm_num) le_rfl (fun i hi ↦ by omega), dite_eq_left (by norm_num : (1 : ℕ) < 2)]
      have hinf : (Finset.univ : Finset (Fin 1)).inf' ⟨0, Finset.mem_univ _⟩
          (fun k ↦ |ripCounterexampleBetaStar ⟨k.1, by omega⟩| -
            |ripCounterexampleBetaStar ⟨k.1 + 1, by omega⟩|) = 9 := by
        refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0) |>.trans_eq ?_)
          (Finset.le_inf' _ _ fun k _ ↦ ?_)
        · dsimp [ripCounterexampleBetaStar]; norm_num
        · fin_cases k; dsimp [ripCounterexampleBetaStar]; norm_num
      rw [hinf]
      dsimp [ripCounterexampleBetaStar]; norm_num
    have hsq_lt : Real.sqrt 101 < 11 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [hnorm, hgap_eq]; linarith

/-- Counterexample for `Sections/intuition.tex` (`app:cor:RIP`, `arXiv:2304.00488v1`): on the
concrete `n = d = r = 2` `RIPSetting` instance `ripCounterexampleSetting` with `β⋆ = (10, 1)`
and `tε = 0.005`, every active entry is positive, yet `β⋆₁ + ε ‖β⋆‖ < β⋆₀ - ε ‖β⋆‖`.
Consequently, the printed interval `[β⋆₀ - ε ‖β⋆‖, β⋆₁ + ε ‖β⋆‖]` for `β₁[0]` is empty and
does not contain `(s2sState X y 1).β 0`, whereas the repaired interval
`[β⋆₀ - ε ‖β⋆‖, β⋆₀ + ε ‖β⋆‖]` holds. -/
theorem erratum_rip_interval_empty_counterexample :
    (∀ i : Fin 2, 0 < ripCounterexampleSetting.βstar i) ∧
      ripCounterexampleSetting.βstar (1 : Fin 2) +
          ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖ <
        ripCounterexampleSetting.βstar (0 : Fin 2) -
          ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖ ∧
      Icc (ripCounterexampleSetting.βstar (0 : Fin 2) -
          ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖)
          (ripCounterexampleSetting.βstar (1 : Fin 2) +
            ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖) = ∅ ∧
      (s2sState ripCounterexampleSetting.X ripCounterexampleSetting.y 1).β (0 : Fin 2) ∉
        Icc (ripCounterexampleSetting.βstar (0 : Fin 2) -
            ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖)
          (ripCounterexampleSetting.βstar (1 : Fin 2) +
            ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖) ∧
      (s2sState ripCounterexampleSetting.X ripCounterexampleSetting.y 1).β (0 : Fin 2) ∈
        Icc (ripCounterexampleSetting.βstar (0 : Fin 2) -
            ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖)
          (ripCounterexampleSetting.βstar (0 : Fin 2) +
            ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖) := by
  have hpos : ∀ i : Fin 2, 0 < ripCounterexampleSetting.βstar i := fun i ↦ by
    fin_cases i <;> dsimp [ripCounterexampleSetting, ripCounterexampleBetaStar] <;> norm_num
  have hnorm : ‖ripCounterexampleSetting.βstar‖ = Real.sqrt 101 := by
    change ‖ripCounterexampleBetaStar‖ = Real.sqrt 101
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    dsimp [ripCounterexampleBetaStar]; norm_num
  have hsq_lt : Real.sqrt 101 < 11 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hlt : ripCounterexampleSetting.βstar (1 : Fin 2) +
      ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖ <
      ripCounterexampleSetting.βstar (0 : Fin 2) -
      ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖ := by
    change (1 : ℝ) + (5 * 0.005) * ‖ripCounterexampleSetting.βstar‖ <
      10 - (5 * 0.005) * ‖ripCounterexampleSetting.βstar‖
    rw [hnorm]; linarith
  have hempty : Icc (ripCounterexampleSetting.βstar (0 : Fin 2) -
      ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖)
      (ripCounterexampleSetting.βstar (1 : Fin 2) +
      ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖) = ∅ :=
    Set.Icc_eq_empty_of_lt hlt
  have hmem : (s2sState ripCounterexampleSetting.X ripCounterexampleSetting.y 1).β (0 : Fin 2) ∈
      Icc (ripCounterexampleSetting.βstar (0 : Fin 2) -
        ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖)
        (ripCounterexampleSetting.βstar (0 : Fin 2) +
        ripCounterexampleSetting.eps * ‖ripCounterexampleSetting.βstar‖) :=
    (s2s_rip_pos ripCounterexampleSetting fun i _ ↦ hpos i).2.2.1 1
      (by simp [ripCounterexampleSetting]) (0 : Fin 2) (by simp [ripCounterexampleSetting])
  refine ⟨hpos, hlt, hempty, ?_, hmem⟩
  rw [hempty]
  exact Set.notMem_empty _

end Papers.arxiv_2304_00488
