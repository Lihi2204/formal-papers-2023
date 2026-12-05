module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Thiru Senthil, "Blockwise inversion and
   algorithms for inverting large partitioned matrices", arXiv:2305.11103,
   https://arxiv.org/abs/2305.11103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2305_11103.ParallelCorrectness

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fused Column-Wise Arrow Accumulation and Diagonally Dominant Parallel Witnesses

This module formalizes Section 5.6 of R. Thiru Senthil,
*"Blockwise inversion and algorithms for inverting large partitioned matrices"*
(`arXiv:2305.11103`), together with canonical Carlson--Markham pivot-invertibility sufficiency via
`Matrix.IsStrictlyRowDiagDominant` and concrete heterogeneous `{2, 3, 4}`-blocked parallel-inversion
witnesses under standard Lean axioms.

## Main declarations

- **Section 5.6 fused column-wise `↑↓` accumulation**:
  `provisionalWeight`, `upDownLevel_grid_apply`, `seqUpDown`, `seqUpDown_indep_init`,
  `newlySettled`, `settledBefore`, `newlySettled_pairwise_disjoint`, `fusedUpDownStepGrid`,
  `fusedUpDownStepsGrid`, `fusedUpDown`, `fusedUpDown_col_independent`, `upDownSettleIter`,
  `upDownIterCount_le_upDownSettleIter`, `upDownIterCount_eq_upDownSettleIter_of_two_pow_sub_one`,
  `fusedUpDown_settle_of_le`, `fusedUpDown_eq_seqUpDown`, `execOp_diagAndUpDown_eq_fusedUpDown`,
  and `figUpDownMap_settle_counterexample`.
- **Strict row-diagonal-dominance sufficiency and `{2, 3, 4}`-blocked witnesses**:
  `isStrictlyRowDiagDominant_hasInvertiblePivotA`,
  `isStrictlyRowDiagDominant_hasInvertiblePivotsAD`,
  `isStrictlyRowDiagDominant_hasDyadicInvertiblePivotsAD`,
  `isStrictlyRowDiagDominant_runBlockedParallelInversion_eq_inv`, `denseDiagDomMatrix`,
  `denseDiagDomMatrix_isStrictlyRowDiagDominant`, `witness9_blocking_parallel_inversion`,
  `witness15_blocking_parallel_inversion`, and `witness21_blocking_parallel_inversion`.

## Source correspondence

- `invertorarticleJCAM.tex`, Section 5.6 (`\label{ssec:arrowops}`,
  lines 1123--1224): clubbing sequential `↑` and `↓` levels into a `(k + 1)`-iteration column-wise
  pass that loads each newly completed inverse block once without inter-column dependencies.
- Sections 4.1--4.3 and 5.1--5.5: canonical sufficient condition
  (`Matrix.IsStrictlyRowDiagDominant`) discharging recursive Schur-complement pivot invertibility
  on dense heterogeneous `{2, 3, 4}` blockings (`m = 9`, `m = 15`, and `m = 21` from
  Table `\ref{tab:blocking}` and Table `\ref{tab:complete}`).

## Formalization Notes

- **Fig. `\ref{fig:updownmap}` iteration count vs. exact settlement stage**
  (`README.md#formalization-notes`, Item 9):
  `upDownIterCount i j = 1 + bitWeight (i ^^^ j)` matches the displayed `8 × 8` matrix in
  Fig. `\ref{fig:updownmap}` and satisfies `upDownIterCount i j ≤ upDownSettleIter i j`, with
  equality on the diagonal and whenever `i ^^^ j = 2 ^ m - 1`. However, when `i ^^^ j` has skipped
  zero bits (such as `(2, 0)` where `2 ^^^ 0 = 2`), `upDownIterCount 2 0 = 2 < 3 =
  upDownSettleIter 2 0`, and `figUpDownMap_settle_counterexample` exhibits a concrete invertible
  `4 × 4` matrix over `ℚ` satisfying `HasDyadicInvertiblePivotsAD` whose `(2, 0)` block in the
  final step is `-1 ≠ 0 = M⁻¹[2, 0]` after iteration `2` and settles to `0 = M⁻¹[2, 0]` at
  iteration `3`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

open Matrix

/-! ### 1. Section 5.6: Fused Column-Wise `↑↓` Accumulation -/

section FusedUpDown

private theorem xor_lt_two_pow_iff_div_eq {x y r : ℕ} :
    x ^^^ y < 2 ^ r ↔ x / 2 ^ r = y / 2 ^ r := by
  constructor
  · intro hlt
    apply Nat.eq_of_testBit_eq; intro m
    have hbit : ∀ z : ℕ, (z / 2 ^ r).testBit m = z.testBit (r + m) := fun z => by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [hbit, hbit]
    have hfalse : (x ^^^ y).testBit (r + m) = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right r m)))
    rw [Nat.testBit_xor] at hfalse
    cases hx : x.testBit (r + m) <;> cases hy : y.testBit (r + m) <;> simp_all
  · intro hdiv
    refine Nat.lt_pow_two_of_testBit (x ^^^ y) fun b hrb => ?_
    have hsplit : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hdb : x / 2 ^ b = y / 2 ^ b := by
      rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
    have htb : x.testBit b = y.testBit b := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdb]
    simp [Nat.testBit_xor, htb]

private theorem two_pow_le_and_lt_succ_iff_log {x j : ℕ} :
    (2 ^ j ≤ x ∧ x < 2 ^ (j + 1)) ↔ (x ≠ 0 ∧ Nat.log 2 x = j) := by
  constructor
  · rintro ⟨hle, hlt⟩
    have hx0 : x ≠ 0 := by have := Nat.two_pow_pos j; omega
    have h1 : j ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hle
    have h2 : Nat.log 2 x < j + 1 := Nat.log_lt_of_lt_pow hx0 hlt
    exact ⟨hx0, by omega⟩
  · rintro ⟨hx0, rfl⟩
    exact ⟨Nat.pow_log_le_self 2 hx0, Nat.lt_pow_succ_log_self (by decide) x⟩

private theorem qpe_same_subproblem_iff {k : ℕ} (j : Fin k) (i c : Fin (2 ^ k)) :
    ((quadrantPartitionEquiv k j.val j.isLt).symm i).1 =
      ((quadrantPartitionEquiv k j.val j.isLt).symm c).1 ↔
      i.val ^^^ c.val < 2 ^ (j.val + 1) := by
  rw [xor_lt_two_pow_iff_div_eq]
  have hi : (((quadrantPartitionEquiv k j.val j.isLt).symm i).1).val = i.val / 2 ^ (j.val + 1) := by
    change i.val / 2 ^ j.val / 2 = _; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hc : (((quadrantPartitionEquiv k j.val j.isLt).symm c).1).val = c.val / 2 ^ (j.val + 1) := by
    change c.val / 2 ^ j.val / 2 = _; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  exact ⟨fun h => by rw [← hi, ← hc, h], fun h => Fin.ext (by rw [hi, hc, h])⟩

private theorem qpe_same_half_iff {k : ℕ} (j : Fin k) (i c : Fin (2 ^ k)) :
    (((quadrantPartitionEquiv k j.val j.isLt).symm i).1 =
        ((quadrantPartitionEquiv k j.val j.isLt).symm c).1 ∧
      ((quadrantPartitionEquiv k j.val j.isLt).symm i).2.1 =
        ((quadrantPartitionEquiv k j.val j.isLt).symm c).2.1) ↔
      i.val ^^^ c.val < 2 ^ j.val := by
  rw [xor_lt_two_pow_iff_div_eq]
  have hi1 : (((quadrantPartitionEquiv k j.val j.isLt).symm i).1).val = i.val / 2 ^ j.val / 2 := rfl
  have hc1 : (((quadrantPartitionEquiv k j.val j.isLt).symm c).1).val = c.val / 2 ^ j.val / 2 := rfl
  have hi2 : (((quadrantPartitionEquiv k j.val j.isLt).symm i).2.1).val =
      (i.val / 2 ^ j.val) % 2 := rfl
  have hc2 : (((quadrantPartitionEquiv k j.val j.isLt).symm c).2.1).val =
      (c.val / 2 ^ j.val) % 2 := rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    rw [hi1, hc1] at hv1; rw [hi2, hc2] at hv2; omega
  · intro h
    exact ⟨Fin.ext (by rw [hi1, hc1, h]), Fin.ext (by rw [hi2, hc2, h])⟩

private theorem qpe_opp_half_iff {k : ℕ} (j : Fin k) (i c : Fin (2 ^ k)) :
    (((quadrantPartitionEquiv k j.val j.isLt).symm i).1 =
        ((quadrantPartitionEquiv k j.val j.isLt).symm c).1 ∧
      ((quadrantPartitionEquiv k j.val j.isLt).symm i).2.1 ≠
        ((quadrantPartitionEquiv k j.val j.isLt).symm c).2.1) ↔
      (2 ^ j.val ≤ i.val ^^^ c.val ∧ i.val ^^^ c.val < 2 ^ (j.val + 1)) := by
  have h1 := qpe_same_subproblem_iff j i c
  have h2 := qpe_same_half_iff j i c
  constructor
  · rintro ⟨hs, hne⟩
    have hlt := h1.mp hs
    have hge : ¬ (i.val ^^^ c.val < 2 ^ j.val) := fun h => hne (h2.mpr h).2
    exact ⟨by omega, hlt⟩
  · rintro ⟨hge, hlt⟩
    refine ⟨h1.mpr hlt, fun heq => ?_⟩
    have := h2.mp ⟨h1.mpr hlt, heq⟩; omega

/-- Provisional off-diagonal multiplier block `W_j(i, t)` at level `j : Fin k`: extracts block
`(r_i, r_t)` of `buf.Rblk l` when `i ∈ A^l` and `t ∈ D^l`, block `(r_i, r_t)` of `buf.L l` when
`i ∈ D^l` and `t ∈ A^l`, and `0` otherwise. -/
def provisionalWeight {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {j : Fin k} {R : Type*} [Zero R]
    (buf : ProvisionalBuffer k sizes j R) (i t : Fin (2 ^ k)) :
    Matrix (Fin (sizes i)) (Fin (sizes t)) R :=
  let p₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i
  let p₂ := (quadrantPartitionEquiv k j.val j.isLt).symm t
  if h : p₁.1 = p₂.1 ∧ p₁.2.1 ≠ p₂.2.1 then
    if hb : p₁.2.1.val = 0 then
      have hb₂ : p₂.2.1.val ≠ 0 := by
        have := p₁.2.1.isLt; have := p₂.2.1.isLt; intro h0; apply h.2; exact Fin.ext (by omega)
      have hi₁ := qpe_eq_A j.isLt i hb
      have hi₂ : quadrantIdxD k j.val j.isLt p₁.1 p₂.2.2 = t := by
        rw [h.1]; exact qpe_eq_D j.isLt t hb₂
      Matrix.of fun r₁ r₂ =>
        buf.Rblk p₁.1 ⟨p₁.2.2, r₁.cast (congrArg sizes hi₁.symm)⟩
          ⟨p₂.2.2, r₂.cast (congrArg sizes hi₂.symm)⟩
    else
      have hb₂ : p₂.2.1.val = 0 := by
        have := p₁.2.1.isLt; have := p₂.2.1.isLt
        by_contra hne; apply h.2; exact Fin.ext (by omega)
      have hi₁ := qpe_eq_D j.isLt i hb
      have hi₂ : quadrantIdxA k j.val j.isLt p₁.1 p₂.2.2 = t := by
        rw [h.1]; exact qpe_eq_A j.isLt t hb₂
      Matrix.of fun r₁ r₂ =>
        buf.L p₁.1 ⟨p₁.2.2, r₁.cast (congrArg sizes hi₁.symm)⟩
          ⟨p₂.2.2, r₂.cast (congrArg sizes hi₂.symm)⟩
  else 0

/-- Block-grid evaluation of `upDownLevel j buf M_inv`: block `(i, c)` is updated iff
`2 ^ j ≤ i ^^^ c < 2 ^ (j + 1)`, in which case it equals the block product sum over all `t` in the
same `2^j`-aligned half-column as `c` (`t ^^^ c < 2 ^ j`). -/
theorem upDownLevel_grid_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (buf : ProvisionalBuffer k sizes j R)
    (M_inv : BlockMatrix sizes sizes R) (i c : Fin (2 ^ k)) :
    blockGridEquiv.symm (upDownLevel j buf M_inv) i c =
      if 2 ^ j.val ≤ i.val ^^^ c.val ∧ i.val ^^^ c.val < 2 ^ (j.val + 1) then
        ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ k) => t.val ^^^ c.val < 2 ^ j.val),
          provisionalWeight buf i t * blockGridEquiv.symm M_inv t c
      else blockGridEquiv.symm M_inv i c := by
  let p₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i
  let p₂ := (quadrantPartitionEquiv k j.val j.isLt).symm c
  have hopp := qpe_opp_half_iff j i c
  by_cases hcond : 2 ^ j.val ≤ i.val ^^^ c.val ∧ i.val ^^^ c.val < 2 ^ (j.val + 1)
  · have hp : p₁.1 = p₂.1 ∧ p₁.2.1 ≠ p₂.2.1 := hopp.mpr hcond
    simp only [hcond, and_self, ↓reduceIte]
    ext r₁ r₂
    simp only [blockGridEquiv_symm_apply, upDownLevel_apply]
    split_ifs with hp' hb
    · have h0 : p₁.2.1.val = 0 := hb
      have hb₂ : p₂.2.1.val = 1 := by
        have := p₁.2.1.isLt; have := p₂.2.1.isLt
        have hne : p₁.2.1.val ≠ p₂.2.1.val := fun he => hp.2 (Fin.ext he)
        omega
      have hi₂ : quadrantIdxD k j.val j.isLt p₁.1 p₂.2.2 = c := by
        rw [hp.1]; exact qpe_eq_D j.isLt c (by change p₂.2.1.val ≠ 0; omega)
      simp only [Matrix.mul_apply, Fintype.sum_sigma, subblockD_apply, Matrix.sum_apply]
      have hflt : Finset.univ.filter (fun t : Fin (2 ^ k) => t.val ^^^ c.val < 2 ^ j.val) =
          Finset.univ.image (quadrantIdxD k j.val j.isLt p₁.1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        rw [← qpe_same_half_iff j t c]
        constructor
        · rintro ⟨ht1, ht2⟩
          refine ⟨((quadrantPartitionEquiv k j.val j.isLt).symm t).2.2, ?_⟩
          rw [hp.1, ht1.symm]
          exact qpe_eq_D j.isLt t (by rw [ht2, hb₂]; decide)
        · rintro ⟨s, rfl⟩
          have hsymm : (quadrantPartitionEquiv k j.val j.isLt).symm
              (quadrantIdxD k j.val j.isLt p₁.1 s) = (p₁.1, 1, s) :=
            (quadrantPartitionEquiv k j.val j.isLt).left_inv (p₁.1, 1, s)
          rw [hsymm]; exact ⟨hp.1, Fin.ext hb₂.symm⟩
      rw [hflt, Finset.sum_image (fun s₁ _ s₂ _ hs => (quadrantIdxD_inj j.isLt hs).2)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsymm : (quadrantPartitionEquiv k j.val j.isLt).symm
          (quadrantIdxD k j.val j.isLt p₁.1 s) = (p₁.1, 1, s) :=
        (quadrantPartitionEquiv k j.val j.isLt).left_inv (p₁.1, 1, s)
      have hpt : p₁.1 = ((quadrantPartitionEquiv k j.val j.isLt).symm
            (quadrantIdxD k j.val j.isLt p₁.1 s)).1 ∧
          p₁.2.1 ≠ ((quadrantPartitionEquiv k j.val j.isLt).symm
            (quadrantIdxD k j.val j.isLt p₁.1 s)).2.1 := by
        rw [hsymm]
        exact ⟨rfl, fun he => by have hv := congrArg Fin.val he; rw [hb] at hv; simp at hv⟩
      refine Finset.sum_congr rfl fun u _ => congrArg₂ (· * ·) ?_ ?_
      · have hpw : provisionalWeight buf i (quadrantIdxD k j.val j.isLt p₁.1 s) r₁ u =
            buf.Rblk p₁.1 ⟨p₁.2.2, r₁.cast (congrArg sizes (qpe_eq_A j.isLt i hb).symm)⟩
              ⟨s, u⟩ := by
          dsimp only [provisionalWeight]
          rw [dite_eq_left_of_eq_true (eq_true hpt), dite_eq_left_of_eq_true (eq_true hb)]
          exact blockEntry_congr buf.Rblk rfl rfl (congrArg (Prod.snd ∘ Prod.snd) hsymm) rfl rfl
        exact hpw.symm
      · exact congrArg (M_inv ⟨quadrantIdxD k j.val j.isLt p₁.1 s, u⟩)
          (blockIndex_ext_val (congrArg Fin.val hi₂) rfl)
    · have hb₂ : p₂.2.1.val = 0 := by
        have := p₁.2.1.isLt; have := p₂.2.1.isLt
        have h1 : p₁.2.1.val ≠ 0 := hb
        by_contra hne; apply hp.2; exact Fin.ext (by omega)
      have hi₂ : quadrantIdxA k j.val j.isLt p₁.1 p₂.2.2 = c := by
        rw [hp.1]; exact qpe_eq_A j.isLt c hb₂
      simp only [Matrix.mul_apply, Fintype.sum_sigma, subblockA_apply, Matrix.sum_apply]
      have hflt : Finset.univ.filter (fun t : Fin (2 ^ k) => t.val ^^^ c.val < 2 ^ j.val) =
          Finset.univ.image (quadrantIdxA k j.val j.isLt p₁.1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        rw [← qpe_same_half_iff j t c]
        constructor
        · rintro ⟨ht1, ht2⟩
          refine ⟨((quadrantPartitionEquiv k j.val j.isLt).symm t).2.2, ?_⟩
          rw [hp.1, ht1.symm]
          exact qpe_eq_A j.isLt t (by rw [ht2]; exact hb₂)
        · rintro ⟨s, rfl⟩
          have hsymm : (quadrantPartitionEquiv k j.val j.isLt).symm
              (quadrantIdxA k j.val j.isLt p₁.1 s) = (p₁.1, 0, s) :=
            (quadrantPartitionEquiv k j.val j.isLt).left_inv (p₁.1, 0, s)
          rw [hsymm]; exact ⟨hp.1, Fin.ext hb₂.symm⟩
      rw [hflt, Finset.sum_image (fun s₁ _ s₂ _ hs => (quadrantIdxA_inj j.isLt hs).2)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsymm : (quadrantPartitionEquiv k j.val j.isLt).symm
          (quadrantIdxA k j.val j.isLt p₁.1 s) = (p₁.1, 0, s) :=
        (quadrantPartitionEquiv k j.val j.isLt).left_inv (p₁.1, 0, s)
      have hpt : p₁.1 = ((quadrantPartitionEquiv k j.val j.isLt).symm
            (quadrantIdxA k j.val j.isLt p₁.1 s)).1 ∧
          p₁.2.1 ≠ ((quadrantPartitionEquiv k j.val j.isLt).symm
            (quadrantIdxA k j.val j.isLt p₁.1 s)).2.1 := by
        rw [hsymm]; exact ⟨rfl, fun he => hb (congrArg Fin.val he)⟩
      refine Finset.sum_congr rfl fun u _ => congrArg₂ (· * ·) ?_ ?_
      · have hpw : provisionalWeight buf i (quadrantIdxA k j.val j.isLt p₁.1 s) r₁ u =
            buf.L p₁.1 ⟨p₁.2.2, r₁.cast (congrArg sizes (qpe_eq_D j.isLt i hb).symm)⟩
              ⟨s, u⟩ := by
          dsimp only [provisionalWeight]
          rw [dite_eq_left_of_eq_true (eq_true hpt), dite_eq_right_of_eq_false (eq_false hb)]
          exact blockEntry_congr buf.L rfl rfl (congrArg (Prod.snd ∘ Prod.snd) hsymm) rfl rfl
        exact hpw.symm
      · exact congrArg (M_inv ⟨quadrantIdxA k j.val j.isLt p₁.1 s, u⟩)
          (blockIndex_ext_val (congrArg Fin.val hi₂) rfl)
    · exact absurd hp hp'
    · exact absurd hp hp'
  · have hnp : ¬ (p₁.1 = p₂.1 ∧ p₁.2.1 ≠ p₂.2.1) := fun hp => hcond (hopp.mp hp)
    simp only [hcond, ↓reduceIte]
    ext r₁ r₂
    simp only [blockGridEquiv_symm_apply, upDownLevel_apply]
    split_ifs with hp'
    · exact absurd hp' hnp
    · exact absurd hp' hnp
    · rfl

/-- Baseline sequential execution of `◇` followed by all `k` levels `1 .. k` of `↑↓` on a
`2^k × 2^k` block matrix (Section 5.6, lines 1137--1165). -/
noncomputable def seqUpDown {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) : BlockMatrix sizes sizes R :=
  applyArrows T_buf (List.range' 1 k) (diagInv1x1 srcMat 0)

/-- Definitional formula for `seqUpDown`. -/
theorem seqUpDown_def {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) :
    seqUpDown T_buf srcMat = applyArrows T_buf (List.range' 1 k) (diagInv1x1 srcMat 0) := rfl

private theorem applyArrows_range'_grid_invariant {k : ℕ} {sizes : Fin (2 ^ k) → ℕ}
    {R : Type*} [CommRing R] (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (M₀ : BlockMatrix sizes sizes R) :
    ∀ (m : ℕ), m ≤ k → ∀ (i c : Fin (2 ^ k)),
      (i = c →
        blockGridEquiv.symm (applyArrows T_buf (List.range' 1 m) M₀) c c =
          blockGridEquiv.symm M₀ c c) ∧
      (∀ (b : Fin k), b.val < m → 2 ^ b.val ≤ i.val ^^^ c.val →
        i.val ^^^ c.val < 2 ^ (b.val + 1) →
        blockGridEquiv.symm (applyArrows T_buf (List.range' 1 m) M₀) i c =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ k) => t.val ^^^ c.val < 2 ^ b.val),
            provisionalWeight (T_buf b) i t *
              blockGridEquiv.symm (applyArrows T_buf (List.range' 1 b.val) M₀) t c)
  | 0, _, _, _ => ⟨fun h => by subst h; rfl, fun b hb => by omega⟩
  | m + 1, hm, i, c => by
    have hmk : m < k := by omega
    have hsplit : List.range' 1 (m + 1) = List.range' 1 m ++ [m + 1] := by
      rw [List.range'_concat, Nat.one_mul, Nat.add_comm]
    have hexec : applyArrows T_buf (List.range' 1 (m + 1)) M₀ =
        upDownLevel ⟨m, hmk⟩ (T_buf ⟨m, hmk⟩) (applyArrows T_buf (List.range' 1 m) M₀) := by
      rw [hsplit, applyArrows_append, applyArrows_singleton_of_mem _ (by omega) hm]; rfl
    refine ⟨fun heq => ?_, fun b hbm hlo hhi => ?_⟩
    · subst heq; rw [hexec, upDownLevel_grid_apply]
      have hnc : ¬ (2 ^ m ≤ i.val ^^^ i.val ∧ i.val ^^^ i.val < 2 ^ (m + 1)) := by
        rw [Nat.xor_self]; have := Nat.two_pow_pos m; omega
      simp only [hnc, ↓reduceIte]
      exact (applyArrows_range'_grid_invariant T_buf M₀ m hmk.le i i).1 rfl
    · rw [hexec, upDownLevel_grid_apply]
      rcases eq_or_ne b.val m with hbm_eq | hbm_ne
      · have hcond : 2 ^ m ≤ i.val ^^^ c.val ∧ i.val ^^^ c.val < 2 ^ (m + 1) := by
          rw [← hbm_eq]; exact ⟨hlo, hhi⟩
        simp only [hcond, and_self, ↓reduceIte]
        have hbfin : b = ⟨m, hmk⟩ := Fin.ext hbm_eq
        subst hbfin; rfl
      · have hlt_m : b.val < m := by omega
        have hnc : ¬ (2 ^ m ≤ i.val ^^^ c.val ∧ i.val ^^^ c.val < 2 ^ (m + 1)) := by
          have hpow : 2 ^ (b.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hlt_m
          omega
        simp only [hnc, ↓reduceIte]
        exact (applyArrows_range'_grid_invariant T_buf M₀ m hmk.le i c).2 b hlt_m hlo hhi

private theorem applyArrows_range'_settled_stable {k : ℕ} {sizes : Fin (2 ^ k) → ℕ}
    {R : Type*} [CommRing R] (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (M₀ : BlockMatrix sizes sizes R) {b m : ℕ} (hbm : b ≤ m) (hmk : m ≤ k)
    {t c : Fin (2 ^ k)} (htc : t.val ^^^ c.val < 2 ^ b) :
    blockGridEquiv.symm (applyArrows T_buf (List.range' 1 b) M₀) t c =
      blockGridEquiv.symm (applyArrows T_buf (List.range' 1 m) M₀) t c := by
  rcases eq_or_ne t c with rfl | hne
  · rw [(applyArrows_range'_grid_invariant T_buf M₀ b (hbm.trans hmk) t t).1 rfl,
      (applyArrows_range'_grid_invariant T_buf M₀ m hmk t t).1 rfl]
  · have hx0 : t.val ^^^ c.val ≠ 0 := fun h => hne (Fin.ext (xor_eq_zero_iff.mp h))
    have hlog_lt : Nat.log 2 (t.val ^^^ c.val) < b := Nat.log_lt_of_lt_pow hx0 htc
    let j : Fin k := ⟨Nat.log 2 (t.val ^^^ c.val), by omega⟩
    have hj_lo : 2 ^ j.val ≤ t.val ^^^ c.val := Nat.pow_log_le_self 2 hx0
    have hj_hi : t.val ^^^ c.val < 2 ^ (j.val + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hlog_m : j.val < m := lt_of_lt_of_le hlog_lt hbm
    rw [(applyArrows_range'_grid_invariant T_buf M₀ b (hbm.trans hmk) t c).2 j hlog_lt hj_lo hj_hi,
      (applyArrows_range'_grid_invariant T_buf M₀ m hmk t c).2 j hlog_m hj_lo hj_hi]

/-- Recursive block-grid equations satisfied by `seqUpDown T_buf srcMat`. -/
theorem seqUpDown_grid_eq {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) (i c : Fin (2 ^ k)) :
    (i = c → blockGridEquiv.symm (seqUpDown T_buf srcMat) c c =
      (blockGridEquiv.symm srcMat c c)⁻¹) ∧
    ((hne : i ≠ c) →
      let b : Fin k := ⟨Nat.log 2 (i.val ^^^ c.val),
        Nat.log_lt_of_lt_pow (fun h => hne (Fin.ext (xor_eq_zero_iff.mp h)))
          (xor_lt_two_pow i.isLt c.isLt)⟩
      blockGridEquiv.symm (seqUpDown T_buf srcMat) i c =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ k) => t.val ^^^ c.val < 2 ^ b.val),
          provisionalWeight (T_buf b) i t *
            blockGridEquiv.symm (seqUpDown T_buf srcMat) t c) := by
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · subst heq
    rw [seqUpDown_def,
      (applyArrows_range'_grid_invariant T_buf (diagInv1x1 srcMat 0) k le_rfl i i).1 rfl]
    ext r₁ r₂; simp [diagInv1x1_apply]
  · intro b
    have hx0 : i.val ^^^ c.val ≠ 0 := fun h => hne (Fin.ext (xor_eq_zero_iff.mp h))
    have hlo : 2 ^ b.val ≤ i.val ^^^ c.val := Nat.pow_log_le_self 2 hx0
    have hhi : i.val ^^^ c.val < 2 ^ (b.val + 1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [seqUpDown_def,
      (applyArrows_range'_grid_invariant T_buf (diagInv1x1 srcMat 0) k le_rfl i c).2
        b b.isLt hlo hhi]
    refine Finset.sum_congr rfl fun t ht => congrArg (provisionalWeight (T_buf b) i t * ·) ?_
    exact applyArrows_range'_settled_stable T_buf (diagInv1x1 srcMat 0) b.isLt.le le_rfl
      (Finset.mem_filter.mp ht).2

/-- Independence of `applyArrows T_buf (List.range' 1 k) (diagInv1x1 srcMat M_init)` from any prior
off-diagonal entries in `M_init`: every off-diagonal block is overwritten at its unique level
`Nat.log 2 (i ^^^ c) < k`. -/
theorem seqUpDown_indep_init {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat M_init : BlockMatrix sizes sizes R) :
    applyArrows T_buf (List.range' 1 k) (diagInv1x1 srcMat M_init) = seqUpDown T_buf srcMat := by
  suffices h : ∀ (n : ℕ) (i c : Fin (2 ^ k)), i.val ^^^ c.val < n →
      blockGridEquiv.symm (applyArrows T_buf (List.range' 1 k) (diagInv1x1 srcMat M_init)) i c =
        blockGridEquiv.symm (seqUpDown T_buf srcMat) i c by
    apply blockGridEquiv.symm.injective; ext i c r₁ r₂
    exact congrFun₂ (h (2 ^ k) i c (xor_lt_two_pow i.isLt c.isLt)) r₁ r₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i c hlt
    rcases eq_or_ne i c with rfl | hne
    · rw [(applyArrows_range'_grid_invariant T_buf (diagInv1x1 srcMat M_init) k le_rfl i i).1 rfl,
        (seqUpDown_grid_eq T_buf srcMat i i).1 rfl]
      ext r₁ r₂; simp [diagInv1x1_apply]
    · have hx0 : i.val ^^^ c.val ≠ 0 := fun h => hne (Fin.ext (xor_eq_zero_iff.mp h))
      let b : Fin k := ⟨Nat.log 2 (i.val ^^^ c.val),
        Nat.log_lt_of_lt_pow hx0 (xor_lt_two_pow i.isLt c.isLt)⟩
      have hlo : 2 ^ b.val ≤ i.val ^^^ c.val := Nat.pow_log_le_self 2 hx0
      have hhi : i.val ^^^ c.val < 2 ^ (b.val + 1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [(applyArrows_range'_grid_invariant T_buf (diagInv1x1 srcMat M_init) k le_rfl i c).2
          b b.isLt hlo hhi,
        (seqUpDown_grid_eq T_buf srcMat i c).2 hne]
      refine Finset.sum_congr rfl fun t ht => congrArg (provisionalWeight (T_buf b) i t * ·) ?_
      have htc : t.val ^^^ c.val < 2 ^ b.val := (Finset.mem_filter.mp ht).2
      rw [applyArrows_range'_settled_stable T_buf (diagInv1x1 srcMat M_init) b.isLt.le le_rfl htc]
      exact ih (i.val ^^^ c.val) hlt t c (lt_of_lt_of_le htc hlo)

/-- Newly settled row indices in column `c` loaded at accumulation step `m` (`m = 0` loads the
diagonal block `t = c` from iteration 1; `m + 1` loads blocks `2^m ≤ t ^^^ c < 2^(m+1)` completed
at iteration `m + 1`). -/
def newlySettled (k : ℕ) (c : Fin (2 ^ k)) (m : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun t =>
    if m = 0 then t = c else 2 ^ (m - 1) ≤ t.val ^^^ c.val ∧ t.val ^^^ c.val < 2 ^ m

/-- Cumulative set of row indices in column `c` whose contributions have been accumulated after `s`
fused steps (`iter = s + 1`). -/
def settledBefore (k : ℕ) (c : Fin (2 ^ k)) (s : ℕ) : Finset (Fin (2 ^ k)) :=
  if s = 0 then ∅ else Finset.univ.filter fun t => t.val ^^^ c.val < 2 ^ (s - 1)

/-- Single-load cache-reuse theorem (Section 5.6, lines 1216--1223): the newly settled block sets
`newlySettled k c m` are pairwise disjoint across all steps `m`, so no completed sub-block `(t, c)`
of `M_inv` is ever loaded into cache in more than one fused iteration. -/
theorem newlySettled_pairwise_disjoint {k : ℕ} (c : Fin (2 ^ k)) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (newlySettled k c m₁) (newlySettled k c m₂) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [newlySettled, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  rcases eq_or_ne m₁ 0 with rfl | hm1
  · simp only [↓reduceIte] at ht1
    simp only [hne.symm, ↓reduceIte] at ht2
    subst ht1; rw [Nat.xor_self] at ht2
    have := Nat.two_pow_pos (m₂ - 1); omega
  · simp only [hm1, ↓reduceIte] at ht1
    rcases eq_or_ne m₂ 0 with rfl | hm2
    · simp only [↓reduceIte] at ht2; subst ht2; rw [Nat.xor_self] at ht1
      have := Nat.two_pow_pos (m₁ - 1); omega
    · simp only [hm2, ↓reduceIte] at ht2
      rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
      · have hpow : 2 ^ m₁ ≤ 2 ^ (m₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · exact hne heq
      · have hpow : 2 ^ m₂ ≤ 2 ^ (m₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega

private theorem disjoint_settledBefore_newlySettled (k : ℕ) (c : Fin (2 ^ k)) (s : ℕ) :
    Disjoint (settledBefore k c s) (newlySettled k c s) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  rcases eq_or_ne s 0 with rfl | hs
  · simp [settledBefore] at h1
  · simp only [settledBefore, newlySettled, hs, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    omega

private theorem settledBefore_succ (k : ℕ) (c : Fin (2 ^ k)) (s : ℕ) :
    settledBefore k c (s + 1) = settledBefore k c s ∪ newlySettled k c s := by
  ext t
  rcases s with _ | m
  · simp only [settledBefore, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.sub_self, Nat.pow_zero, Finset.empty_union, newlySettled, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [Nat.lt_one_iff, xor_eq_zero_iff]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  · simp only [settledBefore, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, newlySettled,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Single step `m` (`0 ≤ m < k`, advancing from iteration `m + 1` to iteration `m + 2`) of the
Section 5.6 column-wise fused `↑↓` accumulation on `BlockGrid`. -/
def fusedUpDownStepGrid {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R) (m : ℕ)
    (G : BlockGrid sizes sizes R) : BlockGrid sizes sizes R :=
  fun i c =>
    if hm : 2 ^ m ≤ i.val ^^^ c.val then
      have hx0 : i.val ^^^ c.val ≠ 0 := by have := Nat.two_pow_pos m; omega
      have hlt : Nat.log 2 (i.val ^^^ c.val) < k :=
        Nat.log_lt_of_lt_pow hx0 (xor_lt_two_pow i.isLt c.isLt)
      let b : Fin k := ⟨Nat.log 2 (i.val ^^^ c.val), hlt⟩
      G i c + ∑ t ∈ newlySettled k c m, provisionalWeight (T_buf b) i t * G t c
    else G i c

/-- Iterated execution of `s` column-wise fused `↑↓` steps (`m = 0 .. s - 1`). -/
def fusedUpDownStepsGrid {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R) :
    ℕ → BlockGrid sizes sizes R → BlockGrid sizes sizes R
  | 0, G => G
  | s + 1, G => fusedUpDownStepGrid T_buf s (fusedUpDownStepsGrid T_buf s G)

/-- Iterative column-wise fused `◇` + `↑↓` method from Section 5.6 (`\label{ssec:arrowops}`,
lines 1197--1223), indexed by 1-based iteration count `iter`:
- `iter = 0`: zero matrix `0`;
- `iter = 1`: `[2^0 × 2^0]` diagonal block inverses `diagInv1x1 srcMat 0` (represented by `1` on the
  diagonal of Fig. `\ref{fig:updownmap}`);
- `iter = s + 1`: result after `s` column-wise accumulation passes (`m = 0 .. s - 1`). -/
noncomputable def fusedUpDown {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) : ℕ → BlockMatrix sizes sizes R
  | 0 => 0
  | s + 1 =>
      blockGridEquiv
        (fusedUpDownStepsGrid T_buf s (blockGridEquiv.symm (diagInv1x1 srcMat 0)))

@[simp] theorem fusedUpDown_zero {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) :
    fusedUpDown T_buf srcMat 0 = 0 := rfl

@[simp] theorem fusedUpDown_one {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) :
    fusedUpDown T_buf srcMat 1 = diagInv1x1 srcMat 0 :=
  blockGridEquiv.apply_symm_apply _

/-- Column-wise parallelizability of `fusedUpDown` (Section 5.6, lines 1218--1220): at every
iteration `iter`, column `c` of `fusedUpDown T_buf srcMat iter` depends on `srcMat` solely through
its `c`-th diagonal block `blockGridEquiv.symm srcMat c c` and zero off-column blocks of `M_inv`. -/
theorem fusedUpDown_col_independent {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (src₁ src₂ : BlockMatrix sizes sizes R) (c : Fin (2 ^ k))
    (hdiag : blockGridEquiv.symm src₁ c c = blockGridEquiv.symm src₂ c c) :
    ∀ (iter : ℕ) (i : Fin (2 ^ k)),
      blockGridEquiv.symm (fusedUpDown T_buf src₁ iter) i c =
        blockGridEquiv.symm (fusedUpDown T_buf src₂ iter) i c
  | 0, i => rfl
  | s + 1, i => by
    dsimp only [fusedUpDown]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    suffices hstep : ∀ (n : ℕ) (j : Fin (2 ^ k)),
        fusedUpDownStepsGrid T_buf n (blockGridEquiv.symm (diagInv1x1 src₁ 0)) j c =
          fusedUpDownStepsGrid T_buf n (blockGridEquiv.symm (diagInv1x1 src₂ 0)) j c from hstep s i
    intro n
    induction n with
    | zero =>
      intro j; ext r₁ r₂
      simp only [fusedUpDownStepsGrid, blockGridEquiv_symm_apply, diagInv1x1_apply]
      split_ifs with hjc
      · subst hjc; rw [hdiag]
      · rfl
    | succ n ih =>
      intro j; dsimp only [fusedUpDownStepsGrid, fusedUpDownStepGrid]
      split_ifs with hm
      · rw [ih j]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by rw [ih t]
      · exact ih j

private theorem fusedUpDown_grid_invariant {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    [CommRing R] (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) :
    ∀ (s : ℕ) (i c : Fin (2 ^ k)),
      (i = c → blockGridEquiv.symm (fusedUpDown T_buf srcMat (s + 1)) c c =
        blockGridEquiv.symm (seqUpDown T_buf srcMat) c c) ∧
      ((hne : i ≠ c) →
        let b : Fin k := ⟨Nat.log 2 (i.val ^^^ c.val),
          Nat.log_lt_of_lt_pow (fun h => hne (Fin.ext (xor_eq_zero_iff.mp h)))
            (xor_lt_two_pow i.isLt c.isLt)⟩
        blockGridEquiv.symm (fusedUpDown T_buf srcMat (s + 1)) i c =
          ∑ t ∈ settledBefore k c (min s (b.val + 1)),
            provisionalWeight (T_buf b) i t *
              blockGridEquiv.symm (seqUpDown T_buf srcMat) t c)
  | 0, i, c => by
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · subst heq
      rw [fusedUpDown_one, (seqUpDown_grid_eq T_buf srcMat i i).1 rfl]
      ext r₁ r₂; simp [diagInv1x1_apply]
    · intro b
      rw [fusedUpDown_one, Nat.zero_min]
      simp only [settledBefore, ↓reduceIte, Finset.sum_empty]
      ext r₁ r₂
      have hne_val : (⟨i, r₁⟩ : BlockIndex sizes).1 ≠ (⟨c, r₂⟩ : BlockIndex sizes).1 := hne
      simp [diagInv1x1_apply, hne_val]
  | s + 1, i, c => by
    have hprev : ∀ j : Fin (2 ^ k),
        fusedUpDownStepsGrid T_buf s (blockGridEquiv.symm (diagInv1x1 srcMat 0)) j c =
          blockGridEquiv.symm (fusedUpDown T_buf srcMat (s + 1)) j c := fun j => by
      dsimp only [fusedUpDown]; rw [Equiv.symm_apply_apply]
    have hcur : blockGridEquiv.symm (fusedUpDown T_buf srcMat (s + 2)) i c =
        fusedUpDownStepGrid T_buf s
          (fusedUpDownStepsGrid T_buf s (blockGridEquiv.symm (diagInv1x1 srcMat 0))) i c := by
      dsimp only [fusedUpDown, fusedUpDownStepsGrid]; rw [Equiv.symm_apply_apply]
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · subst heq
      rw [hcur]; dsimp only [fusedUpDownStepGrid]
      have hnc : ¬ (2 ^ s ≤ i.val ^^^ i.val) := by
        rw [Nat.xor_self]; have := Nat.two_pow_pos s; omega
      rw [dite_eq_right_of_eq_false (eq_false hnc), hprev i]
      exact (fusedUpDown_grid_invariant T_buf srcMat s i i).1 rfl
    · intro b
      have hx0 : i.val ^^^ c.val ≠ 0 := fun h => hne (Fin.ext (xor_eq_zero_iff.mp h))
      have hlo : 2 ^ b.val ≤ i.val ^^^ c.val := Nat.pow_log_le_self 2 hx0
      have hhi : i.val ^^^ c.val < 2 ^ (b.val + 1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [hcur]; dsimp only [fusedUpDownStepGrid]
      by_cases hsb : s ≤ b.val
      · have hm : 2 ^ s ≤ i.val ^^^ c.val :=
          le_trans (Nat.pow_le_pow_right (by decide) hsb) hlo
        rw [dite_eq_left_of_eq_true (eq_true hm), hprev i,
          (fusedUpDown_grid_invariant T_buf srcMat s i c).2 hne]
        have hmin1 : min s (b.val + 1) = s := Nat.min_eq_left (by omega)
        have hmin2 : min (s + 1) (b.val + 1) = s + 1 := Nat.min_eq_left (by omega)
        rw [hmin1, hmin2, settledBefore_succ,
          Finset.sum_union (disjoint_settledBefore_newlySettled k c s)]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hprev t]
        congr 1
        rcases eq_or_ne t c with rfl | htne
        · exact (fusedUpDown_grid_invariant T_buf srcMat s t t).1 rfl
        · simp only [newlySettled, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rcases eq_or_ne s 0 with rfl | hs0
          · simp only [↓reduceIte] at ht; exact absurd ht htne
          · simp only [hs0, ↓reduceIte] at ht
            have htx0 : t.val ^^^ c.val ≠ 0 := fun h => htne (Fin.ext (xor_eq_zero_iff.mp h))
            have hlog_t : Nat.log 2 (t.val ^^^ c.val) = s - 1 :=
              (two_pow_le_and_lt_succ_iff_log.mp ⟨ht.1, by
                rw [show s - 1 + 1 = s by omega]; exact ht.2⟩).2
            rw [(fusedUpDown_grid_invariant T_buf srcMat s t c).2 htne]
            let bt : Fin k := ⟨Nat.log 2 (t.val ^^^ c.val),
              Nat.log_lt_of_lt_pow htx0 (xor_lt_two_pow t.isLt c.isLt)⟩
            have hbt_val : bt.val + 1 = s := by change Nat.log 2 _ + 1 = s; omega
            have hmin_t : min s (bt.val + 1) = bt.val + 1 := by rw [hbt_val, min_self]
            change ∑ u ∈ settledBefore k c (min s (bt.val + 1)),
                provisionalWeight (T_buf bt) t u * _ = _
            rw [hmin_t]
            simp only [settledBefore, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact ((seqUpDown_grid_eq T_buf srcMat t c).2 htne).symm
      · have hgt : b.val + 1 ≤ s := by omega
        have hnm : ¬ (2 ^ s ≤ i.val ^^^ c.val) := by
          have hpow : 2 ^ (b.val + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hgt
          omega
        rw [dite_eq_right_of_eq_false (eq_false hnm), hprev i,
          (fusedUpDown_grid_invariant T_buf srcMat s i c).2 hne,
          Nat.min_eq_right hgt, Nat.min_eq_right (by omega)]

/-- Exact 1-indexed iteration stage at which block `(i, j)` finishes accumulating in the fused
column-wise `↑↓` pass: `1` on the diagonal (`i = j`) and `2 + Nat.log 2 (i ^^^ j)` off-diagonal. -/
def upDownSettleIter (i j : ℕ) : ℕ :=
  if i = j then 1 else 2 + Nat.log 2 (i ^^^ j)

/-- Definitional formula for `upDownSettleIter`. -/
theorem upDownSettleIter_def (i j : ℕ) :
    upDownSettleIter i j = if i = j then 1 else 2 + Nat.log 2 (i ^^^ j) := rfl

@[simp, grind =] theorem upDownSettleIter_self (i : ℕ) : upDownSettleIter i i = 1 := by
  simp [upDownSettleIter_def]

/-- Symmetry of `upDownSettleIter`. -/
theorem upDownSettleIter_symm (i j : ℕ) : upDownSettleIter i j = upDownSettleIter j i := by
  rw [upDownSettleIter_def, upDownSettleIter_def, Nat.xor_comm]
  split_ifs <;> omega

/-- Uniform bound `upDownSettleIter i j ≤ k + 1` for all `i, j < 2 ^ k`. -/
theorem upDownSettleIter_le_add_one {k i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    upDownSettleIter i j ≤ k + 1 := by
  rw [upDownSettleIter_def]
  split_ifs with h
  · omega
  · have hx0 : i ^^^ j ≠ 0 := fun hx => h (xor_eq_zero_iff.mp hx)
    have hlt : Nat.log 2 (i ^^^ j) < k := Nat.log_lt_of_lt_pow hx0 (xor_lt_two_pow hi hj)
    omega

/-- Dominance inequality comparing Fig. `\ref{fig:updownmap}` (`upDownIterCount`) against the exact
settlement stage (`upDownSettleIter`): `upDownIterCount i j ≤ upDownSettleIter i j` for all `i, j`.
-/
theorem upDownIterCount_le_upDownSettleIter (i j : ℕ) :
    upDownIterCount i j ≤ upDownSettleIter i j := by
  rw [upDownIterCount_def, upDownSettleIter_def]
  split_ifs with h
  · subst h; simp
  · have hlt : i ^^^ j < 2 ^ (Nat.log 2 (i ^^^ j) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (i ^^^ j)
    have hbw := bitWeight_le_of_lt_two_pow hlt
    omega

/-- Exact agreement `upDownIterCount i j = upDownSettleIter i j` whenever `i ^^^ j = 2 ^ m - 1`
(covering both the diagonal `m = 0` and all contiguous-ones XOR masks `m ≥ 1`). -/
theorem upDownIterCount_eq_upDownSettleIter_of_two_pow_sub_one {i j m : ℕ}
    (hxor : i ^^^ j = 2 ^ m - 1) :
    upDownIterCount i j = upDownSettleIter i j := by
  rcases m with _ | m
  · have hij : i = j := xor_eq_zero_iff.mp (by simpa using hxor)
    subst hij; simp
  · have hij : i ≠ j := by
      intro heq; subst heq; rw [Nat.xor_self] at hxor
      have : 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
      omega
    have hbw : ∀ n : ℕ, bitWeight (2 ^ n - 1) = n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hodd : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [Nat.pow_succ]; omega
        rw [hodd, bitWeight_two_mul_add_one, ih]
    have hlog : Nat.log 2 (2 ^ (m + 1) - 1) = m := by
      refine (two_pow_le_and_lt_succ_iff_log.mp ⟨?_, ?_⟩).2
      · rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
      · have := Nat.two_pow_pos (m + 1); omega
    rw [upDownIterCount_def, upDownSettleIter_def]
    simp only [hij, ↓reduceIte, hxor, hbw, hlog]; omega

/-- Blockwise settlement theorem: for every `(i, c)` and every iteration `iter ≥ upDownSettleIter
i.val c.val`, block `(i, c)` of `fusedUpDown T_buf srcMat iter` equals block `(i, c)` of
`seqUpDown T_buf srcMat`. -/
theorem fusedUpDown_settle_of_le {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) {i c : Fin (2 ^ k)} {iter : ℕ}
    (hiter : upDownSettleIter i.val c.val ≤ iter) :
    blockGridEquiv.symm (fusedUpDown T_buf srcMat iter) i c =
      blockGridEquiv.symm (seqUpDown T_buf srcMat) i c := by
  have hpos : 1 ≤ upDownSettleIter i.val c.val := by
    rw [upDownSettleIter_def]; split_ifs <;> omega
  obtain ⟨s, rfl⟩ : ∃ s, iter = s + 1 := ⟨iter - 1, by omega⟩
  rcases eq_or_ne i c with rfl | hne
  · exact (fusedUpDown_grid_invariant T_buf srcMat s i i).1 rfl
  · have hval_ne : i.val ≠ c.val := fun hv => hne (Fin.ext hv)
    rw [upDownSettleIter_def] at hiter
    simp only [hval_ne, ↓reduceIte] at hiter
    rw [(fusedUpDown_grid_invariant T_buf srcMat s i c).2 hne,
      (seqUpDown_grid_eq T_buf srcMat i c).2 hne]
    let b : Fin k := ⟨Nat.log 2 (i.val ^^^ c.val),
      Nat.log_lt_of_lt_pow (fun h => hval_ne (xor_eq_zero_iff.mp h))
        (xor_lt_two_pow i.isLt c.isLt)⟩
    have hbs : b.val + 1 ≤ s := by change Nat.log 2 _ + 1 ≤ s; omega
    have hmin : min s (b.val + 1) = b.val + 1 := Nat.min_eq_right hbs
    change ∑ t ∈ settledBefore k c (min s (b.val + 1)),
        provisionalWeight (T_buf b) i t * _ = _
    rw [hmin]
    simp only [settledBefore, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rfl

/-- Main equivalence theorem for Section 5.6: after `k + 1` iterations, the column-wise fused
method `fusedUpDown` produces the exact same `2^k × 2^k` block matrix as `seqUpDown`. -/
theorem fusedUpDown_eq_seqUpDown {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R)
    (srcMat : BlockMatrix sizes sizes R) :
    fusedUpDown T_buf srcMat (k + 1) = seqUpDown T_buf srcMat := by
  apply blockGridEquiv.symm.injective
  ext i c r₁ r₂
  exact congrFun₂ (fusedUpDown_settle_of_le T_buf srcMat
    (upDownSettleIter_le_add_one i.isLt c.isLt)) r₁ r₂

/-- Direct state-machine substitution theorem: executing `.diagAndUpDown src (List.range' 1 k)` on
any `ParallelState` is identical to updating `M_inv` via `fusedUpDown` in `k + 1` iterations. -/
theorem execOp_diagAndUpDown_eq_fusedUpDown {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    [CommRing R] (M : BlockMatrix sizes sizes R) (src : MatrixSource)
    (st : ParallelState k sizes R) :
    execOp M (.diagAndUpDown src (List.range' 1 k)) st =
      { st with M_inv := fusedUpDown st.T_buf (readSourceMatrix st M src) (k + 1) } := by
  rw [execOp_diagAndUpDown, seqUpDown_indep_init, ← fusedUpDown_eq_seqUpDown]

/-- Concrete `4 × 4` (`k = 2`) counterexample over `ℚ` to reading `upDownIterCount` in
Fig. `\ref{fig:updownmap}` as the exact completion iteration of every sub-block
(`README.md#formalization-notes`,
Item 9): on the lower-unitriangular block matrix `M` satisfying `HasDyadicInvertiblePivotsAD`,
at final step `stepid = 7`, `upDownIterCount 2 0 = 2 < 3 = upDownSettleIter 2 0`, block `(2, 0)`
of `fusedUpDown` at iteration `2` equals `-1 ≠ 0 = M⁻¹[2, 0]`, and at iteration `3` the entire
`fusedUpDown` matrix equals `M⁻¹`. -/
theorem figUpDownMap_settle_counterexample :
    let sizes1 : Fin (2 ^ 2) → ℕ := fun _ => 1
    let M : BlockMatrix sizes1 sizes1 ℚ := Matrix.of fun ⟨i, _⟩ ⟨j, _⟩ =>
      if i.val = j.val then 1
      else if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ (j.val = 0 ∨ j.val = 1)) then 1
      else 0
    let st₆ := execStepsFrom 2 sizes1 M 1 6 (initParallelState 2 sizes1 ℚ)
    let srcMat := readSourceMatrix st₆ M (.provisional 1)
    HasDyadicInvertiblePivotsAD M ∧
    upDownIterCount 2 0 = 2 ∧
    upDownSettleIter 2 0 = 3 ∧
    fusedUpDown st₆.T_buf srcMat 2 ⟨2, 0⟩ ⟨0, 0⟩ ≠ M⁻¹ ⟨2, 0⟩ ⟨0, 0⟩ ∧
    fusedUpDown st₆.T_buf srcMat 3 = M⁻¹ := by
  intro sizes1 M st₆ srcMat
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℚ)⁻¹ = 1 := inv_one
  have hB0 : quadB M = 0 := by decide
  have hD1 : quadD M = 1 := by decide
  have hA_piv : HasDyadicInvertiblePivotsAD (quadA M) := by
    rw [hasDyadicInvertiblePivotsAD_succ]
    have hAA : quadA (quadA M) = 1 := by decide
    have hAB : quadB (quadA M) = 0 := by decide
    have hAD : quadD (quadA M) = 1 := by decide
    have hSA1 : schurComplementA (quadA (quadA M)) (quadB (quadA M))
        (quadC (quadA M)) (quadD (quadA M)) = 1 := by
      rw [schurComplementA_def, hAB, hAD]; simp
    have hSD1 : schurComplementD (quadA (quadA M)) (quadB (quadA M))
        (quadC (quadA M)) (quadD (quadA M)) = 1 := by
      rw [schurComplementD_def, hAA, hAB]; simp
    rw [hasDyadicInvertiblePivotsAD_zero, hasDyadicInvertiblePivotsAD_zero,
      hasDyadicInvertiblePivotsAD_zero, hasDyadicInvertiblePivotsAD_zero, hSA1, hSD1, hAA, hAD]
    exact ⟨isUnit_one, isUnit_one, isUnit_one, isUnit_one⟩
  have hD_piv : HasDyadicInvertiblePivotsAD (quadD M) := by
    rw [hD1, hasDyadicInvertiblePivotsAD_succ]
    let I2 : BlockMatrix (rightHalf sizes1) (rightHalf sizes1) ℚ := 1
    have h11 : quadA I2 = 1 := by decide
    have h12 : quadB I2 = 0 := by decide
    have h22 : quadD I2 = 1 := by decide
    have hSA2 : schurComplementA (quadA I2) (quadB I2) (quadC I2) (quadD I2) = 1 := by
      rw [schurComplementA_def, h12, h22]; simp
    have hSD2 : schurComplementD (quadA I2) (quadB I2) (quadC I2) (quadD I2) = 1 := by
      rw [schurComplementD_def, h11, h12]; simp
    rw [hasDyadicInvertiblePivotsAD_zero, hasDyadicInvertiblePivotsAD_zero,
      hasDyadicInvertiblePivotsAD_zero, hasDyadicInvertiblePivotsAD_zero, hSA2, hSD2, h11, h22]
    exact ⟨isUnit_one, isUnit_one, isUnit_one, isUnit_one⟩
  have hM_piv : HasDyadicInvertiblePivotsAD M := by
    rw [hasDyadicInvertiblePivotsAD_succ]
    have hSA : schurComplementA (quadA M) (quadB M) (quadC M) (quadD M) = quadD M := by
      rw [schurComplementA_def, hB0]; simp
    have hSD : schurComplementD (quadA M) (quadB M) (quadC M) (quadD M) = quadA M := by
      rw [schurComplementD_def, hB0]; simp
    rw [hSA, hSD]; exact ⟨hA_piv, hD_piv, hD_piv, hA_piv⟩
  have hstep7 : decodeStepOp 2 7 = .diagAndUpDown (.provisional 1) (List.range' 1 2) := by decide
  have hrun7 : (runParallelInversion 2 sizes1 M).M_inv = fusedUpDown st₆.T_buf srcMat 3 := by
    rw [runParallelInversion_def, show stepCount 2 = 6 + 1 by rfl, execStepsFrom_add,
      execStepsFrom_succ, execStepsFrom_zero, execStep_def, show 1 + 6 = 7 by rfl, hstep7,
      execOp_diagAndUpDown_eq_fusedUpDown]
  have hfused3 : fusedUpDown st₆.T_buf srcMat 3 = M⁻¹ := by
    rw [← hrun7, hM_piv.runParallelInversion_eq_inv]
  let N : BlockMatrix sizes1 sizes1 ℚ := Matrix.of fun ⟨i, _⟩ ⟨j, _⟩ =>
    if i.val = j.val then 1
    else if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then -1
    else 0
  have hMN : M * N = 1 := by
    ext ⟨i, r⟩ ⟨j, c⟩
    have hr : r = 0 := Subsingleton.elim _ _
    have hc : c = 0 := Subsingleton.elim _ _
    subst hr hc
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
    dsimp only [sizes1, M, N, Matrix.of_apply]
    simp only [Fin.sum_univ_one]
    change ∑ x : Fin 4, _ = _
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
  have hMinv_eq : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  have hMinv_20 : M⁻¹ ⟨2, 0⟩ ⟨0, 0⟩ = 0 := by rw [hMinv_eq]; decide
  have hMinv_00 : blockGridEquiv.symm (seqUpDown st₆.T_buf srcMat) 0 0 = 1 := by
    rw [← fusedUpDown_eq_seqUpDown, hfused3, hMinv_eq]
    ext r c
    have hr : r = 0 := Subsingleton.elim _ _
    have hc : c = 0 := Subsingleton.elim _ _
    subst hr hc; decide
  have hst6_T2 : st₆.T_buf ⟨1, by decide⟩ =
      computeLRSLevel ⟨1, by decide⟩ M
        (execStepsFrom 2 sizes1 M 1 3 (initParallelState 2 sizes1 ℚ)).M_inv := by
    have hd6 : stepTarget (decodeStepOp 2 6) ≠ .provisional 2 := by decide
    have hd5 : stepTarget (decodeStepOp 2 5) ≠ .provisional 2 := by decide
    have hd4 : decodeStepOp 2 4 = .computeLRS .inputMatrix 2 := by decide
    have hsplit6 : st₆ = execStep 2 sizes1 M 6 (execStep 2 sizes1 M 5
        (execStep 2 sizes1 M 4
          (execStepsFrom 2 sizes1 M 1 3 (initParallelState 2 sizes1 ℚ)))) := by
      dsimp only [st₆]
      rw [show (6 : ℕ) = 3 + 3 by rfl, execStepsFrom_add, execStepsFrom_succ, execStepsFrom_succ,
        execStepsFrom_succ, execStepsFrom_zero]
    rw [hsplit6,
      (execStep_preserves_nonTarget 2 sizes1 M 6 _).1 ⟨1, by decide⟩ hd6,
      (execStep_preserves_nonTarget 2 sizes1 M 5 _).1 ⟨1, by decide⟩ hd5,
      execStep_def, hd4, execOp_computeLRS]
    simp
  have hst3_D : subblockD (execStepsFrom 2 sizes1 M 1 3 (initParallelState 2 sizes1 ℚ)).M_inv
      1 (by decide) 0 = 1 := by
    set st₀ := initParallelState 2 sizes1 ℚ
    have hd2 : decodeStepOp 2 2 = .computeLRS .inputMatrix 1 := by decide
    have hd3 : decodeStepOp 2 3 = .diagAndUpDown (.provisional 1) [1] := by decide
    set st₁ := execStep 2 sizes1 M 1 st₀
    have hMB1 : subblockB M 0 (by decide) 1 = 0 := by
      ext ⟨r, u⟩ ⟨c, v⟩; fin_cases r; fin_cases c
      have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv; decide
    have hMC1 : subblockC M 0 (by decide) 1 = 0 := by
      ext ⟨r, u⟩ ⟨c, v⟩; fin_cases r; fin_cases c
      have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv; decide
    have hMA1 : subblockA M 0 (by decide) 1 = 1 := by
      ext ⟨r, u⟩ ⟨c, v⟩; fin_cases r; fin_cases c
      have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv; decide
    have hMD1 : subblockD M 0 (by decide) 1 = 1 := by
      ext ⟨r, u⟩ ⟨c, v⟩; fin_cases r; fin_cases c
      have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv; decide
    set st₂ := execStep 2 sizes1 M 2 st₁
    have hbuf0 : st₂.T_buf ⟨0, by decide⟩ = computeLRSLevel ⟨0, by decide⟩ M st₁.M_inv := by
      simp [st₂, execStep_def, hd2, execOp_computeLRS]
    have hL1 : (st₂.T_buf ⟨0, by decide⟩).L 1 = 0 := by rw [hbuf0, computeLRSLevel_L, hMC1]; simp
    have hR1 : (st₂.T_buf ⟨0, by decide⟩).Rblk 1 = 0 := by
      rw [hbuf0, computeLRSLevel_Rblk, hMB1]; simp
    have hR_app : ∀ (l : Fin 2) x y, l = 1 → (st₂.T_buf ⟨0, by decide⟩).Rblk l x y = 0 := by
      rintro _ x y rfl; rw [hR1]; rfl
    have hL_app : ∀ (l : Fin 2) x y, l = 1 → (st₂.T_buf ⟨0, by decide⟩).L l x y = 0 := by
      rintro _ x y rfl; rw [hL1]; rfl
    have hSD1 : (st₂.T_buf ⟨0, by decide⟩).SD 1 = 1 := by
      rw [hbuf0, computeLRSLevel_SD, hMA1, hMB1]; simp
    have hSA1 : (st₂.T_buf ⟨0, by decide⟩).SA 1 = 1 := by
      rw [hbuf0, computeLRSLevel_SA, hMD1, hMC1]; simp
    have hS2 : blockGridEquiv.symm (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS 2 2 = 1 := by
      ext r c
      have hr : r = 0 := Subsingleton.elim _ _
      have hc : c = 0 := Subsingleton.elim _ _
      subst hr hc
      have hsub := congrFun₂ ((st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS_subblockA 1)
        ⟨0, ⟨0, by decide⟩⟩ ⟨0, ⟨0, by decide⟩⟩
      rw [hSD1, subblockA_apply, Matrix.one_apply_eq] at hsub
      rw [blockGridEquiv_symm_apply, Matrix.one_apply_eq]
      exact (congrArg₂ (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS
        (blockIndex_ext_val (by decide) rfl) (blockIndex_ext_val (by decide) rfl)).trans hsub
    have hS3 : blockGridEquiv.symm (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS 3 3 = 1 := by
      ext r c
      have hr : r = 0 := Subsingleton.elim _ _
      have hc : c = 0 := Subsingleton.elim _ _
      subst hr hc
      have hsub := congrFun₂ ((st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS_subblockD 1)
        ⟨0, ⟨0, by decide⟩⟩ ⟨0, ⟨0, by decide⟩⟩
      rw [hSA1, subblockD_apply, Matrix.one_apply_eq] at hsub
      rw [blockGridEquiv_symm_apply, Matrix.one_apply_eq]
      exact (congrArg₂ (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS
        (blockIndex_ext_val (by decide) rfl) (blockIndex_ext_val (by decide) rfl)).trans hsub
    have hstep3_eq : execStepsFrom 2 sizes1 M 1 3 st₀ = execStep 2 sizes1 M 3 st₂ := by
      rw [execStepsFrom_succ, execStepsFrom_succ, execStepsFrom_succ, execStepsFrom_zero]
    rw [hstep3_eq, execStep_def, hd3, execOp_diagAndUpDown,
      readSourceMatrix_provisional _ _ (by decide) (by decide),
      applyArrows_singleton_of_mem _ (by decide) (by decide)]
    dsimp only
    ext ⟨r, u⟩ ⟨c, v⟩
    rw [subblockD_apply]
    fin_cases r <;> fin_cases c
    · have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv
      rw [Matrix.one_apply_eq]
      have hidx : quadrantIdxD 2 1 (by decide) 0 0 = (2 : Fin (2 ^ 2)) := by decide
      have hgrid := upDownLevel_grid_apply ⟨0, by decide⟩ (st₂.T_buf ⟨0, by decide⟩)
        (diagInv1x1 (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS st₂.M_inv) 2 2
      have hnc : ¬ (2 ^ 0 ≤ (2 : Fin (2 ^ 2)).val ^^^ (2 : Fin (2 ^ 2)).val ∧
          (2 : Fin (2 ^ 2)).val ^^^ (2 : Fin (2 ^ 2)).val < 2 ^ 1) := by decide
      simp only [hnc, ↓reduceIte] at hgrid
      have h00 := congrFun₂ hgrid 0 0
      rw [blockGridEquiv_symm_apply, blockGridEquiv_symm_apply, diagInv1x1_apply] at h00
      simp only [↓reduceDIte, hS2, h1inv] at h00
      rw [Subsingleton.elim (Fin.cast _ 0) 0, Matrix.one_apply_eq] at h00
      exact (congrArg₂ _ (blockIndex_ext_val (congrArg Fin.val hidx) rfl)
        (blockIndex_ext_val (congrArg Fin.val hidx) rfl)).trans h00
    · have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv
      rw [Matrix.one_apply_ne (by decide)]
      have hidx0 : quadrantIdxD 2 1 (by decide) 0 0 = (2 : Fin (2 ^ 2)) := by decide
      have hidx1 : quadrantIdxD 2 1 (by decide) 0 1 = (3 : Fin (2 ^ 2)) := by decide
      have hgrid := upDownLevel_grid_apply ⟨0, by decide⟩ (st₂.T_buf ⟨0, by decide⟩)
        (diagInv1x1 (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS st₂.M_inv) 2 3
      have hcnd : 2 ^ 0 ≤ (2 : Fin (2 ^ 2)).val ^^^ (3 : Fin (2 ^ 2)).val ∧
          (2 : Fin (2 ^ 2)).val ^^^ (3 : Fin (2 ^ 2)).val < 2 ^ 1 := by decide
      simp only [hcnd, and_self, ↓reduceIte] at hgrid
      have hw0 : provisionalWeight (st₂.T_buf ⟨0, by decide⟩) 2 3 = 0 := by
        dsimp only [provisionalWeight]
        have hp : ((quadrantPartitionEquiv 2 0 (by decide)).symm 2).1 =
            ((quadrantPartitionEquiv 2 0 (by decide)).symm 3).1 ∧
            ((quadrantPartitionEquiv 2 0 (by decide)).symm 2).2.1 ≠
            ((quadrantPartitionEquiv 2 0 (by decide)).symm 3).2.1 := by decide
        have hb : ((quadrantPartitionEquiv 2 0 (by decide)).symm 2).2.1.val = 0 := by decide
        rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hb)]
        have hp1 : ((quadrantPartitionEquiv 2 0 (by decide)).symm 2).1 = 1 := by decide
        ext a b; exact hR_app _ _ _ hp1
      have hflt3 :
          Finset.univ.filter (fun t : Fin (2 ^ 2) => t.val ^^^ (3 : Fin (2 ^ 2)).val < 2 ^ 0) =
            {3} := by decide
      rw [hflt3, Finset.sum_singleton, hw0, zero_mul] at hgrid
      have h00 := congrFun₂ hgrid 0 0
      rw [blockGridEquiv_symm_apply] at h00
      exact (congrArg₂ _ (blockIndex_ext_val (congrArg Fin.val hidx0) rfl)
        (blockIndex_ext_val (congrArg Fin.val hidx1) rfl)).trans h00
    · have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv
      rw [Matrix.one_apply_ne (by decide)]
      have hidx0 : quadrantIdxD 2 1 (by decide) 0 0 = (2 : Fin (2 ^ 2)) := by decide
      have hidx1 : quadrantIdxD 2 1 (by decide) 0 1 = (3 : Fin (2 ^ 2)) := by decide
      have hgrid := upDownLevel_grid_apply ⟨0, by decide⟩ (st₂.T_buf ⟨0, by decide⟩)
        (diagInv1x1 (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS st₂.M_inv) 3 2
      have hcnd : 2 ^ 0 ≤ (3 : Fin (2 ^ 2)).val ^^^ (2 : Fin (2 ^ 2)).val ∧
          (3 : Fin (2 ^ 2)).val ^^^ (2 : Fin (2 ^ 2)).val < 2 ^ 1 := by decide
      simp only [hcnd, and_self, ↓reduceIte] at hgrid
      have hw0 : provisionalWeight (st₂.T_buf ⟨0, by decide⟩) 3 2 = 0 := by
        dsimp only [provisionalWeight]
        have hp : ((quadrantPartitionEquiv 2 0 (by decide)).symm 3).1 =
            ((quadrantPartitionEquiv 2 0 (by decide)).symm 2).1 ∧
            ((quadrantPartitionEquiv 2 0 (by decide)).symm 3).2.1 ≠
            ((quadrantPartitionEquiv 2 0 (by decide)).symm 2).2.1 := by decide
        have hb : ((quadrantPartitionEquiv 2 0 (by decide)).symm 3).2.1.val ≠ 0 := by decide
        rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_right_of_eq_false (eq_false hb)]
        have hp1 : ((quadrantPartitionEquiv 2 0 (by decide)).symm 3).1 = 1 := by decide
        ext a b; exact hL_app _ _ _ hp1
      have hflt2 :
          Finset.univ.filter (fun t : Fin (2 ^ 2) => t.val ^^^ (2 : Fin (2 ^ 2)).val < 2 ^ 0) =
            {2} := by decide
      rw [hflt2, Finset.sum_singleton, hw0, zero_mul] at hgrid
      have h00 := congrFun₂ hgrid 0 0
      rw [blockGridEquiv_symm_apply] at h00
      exact (congrArg₂ _ (blockIndex_ext_val (congrArg Fin.val hidx1) rfl)
        (blockIndex_ext_val (congrArg Fin.val hidx0) rfl)).trans h00
    · have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu hv
      rw [Matrix.one_apply_eq]
      have hidx : quadrantIdxD 2 1 (by decide) 0 1 = (3 : Fin (2 ^ 2)) := by decide
      have hgrid := upDownLevel_grid_apply ⟨0, by decide⟩ (st₂.T_buf ⟨0, by decide⟩)
        (diagInv1x1 (st₂.T_buf ⟨0, by decide⟩).toBlockMatrixS st₂.M_inv) 3 3
      have hnc : ¬ (2 ^ 0 ≤ (3 : Fin (2 ^ 2)).val ^^^ (3 : Fin (2 ^ 2)).val ∧
          (3 : Fin (2 ^ 2)).val ^^^ (3 : Fin (2 ^ 2)).val < 2 ^ 1) := by decide
      simp only [hnc, ↓reduceIte] at hgrid
      have h00 := congrFun₂ hgrid 0 0
      rw [blockGridEquiv_symm_apply, blockGridEquiv_symm_apply, diagInv1x1_apply] at h00
      simp only [↓reduceDIte, hS3, h1inv] at h00
      rw [Subsingleton.elim (Fin.cast _ 0) 0, Matrix.one_apply_eq] at h00
      exact (congrArg₂ _ (blockIndex_ext_val (congrArg Fin.val hidx) rfl)
        (blockIndex_ext_val (congrArg Fin.val hidx) rfl)).trans h00
  have hfused2_val : fusedUpDown st₆.T_buf srcMat 2 ⟨2, 0⟩ ⟨0, 0⟩ = -1 := by
    have hgrid := (fusedUpDown_grid_invariant st₆.T_buf srcMat 1 (2 : Fin 4) (0 : Fin 4)).2
      (by decide)
    have hflt : settledBefore 2 (0 : Fin 4)
        (min 1 (Nat.log 2 ((2 : Fin 4).val ^^^ (0 : Fin 4).val) + 1)) = {0} := by decide
    have hentry := congrFun₂ hgrid 0 0
    rw [blockGridEquiv_symm_apply] at hentry
    rw [hentry]
    change (∑ t ∈ settledBefore 2 (0 : Fin 4)
        (min 1 (Nat.log 2 ((2 : Fin 4).val ^^^ (0 : Fin 4).val) + 1)),
        provisionalWeight (st₆.T_buf ⟨1, by decide⟩) 2 t *
          blockGridEquiv.symm (seqUpDown st₆.T_buf srcMat) t 0) 0 0 = -1
    rw [hflt, Finset.sum_singleton, hMinv_00, Matrix.mul_one]
    have hL_top : (st₆.T_buf ⟨1, by decide⟩).L 0 = -subblockC M 1 (by decide) 0 := by
      rw [hst6_T2, computeLRSLevel_L, hst3_D, Matrix.one_mul]
    dsimp only [provisionalWeight]
    have hp : ((quadrantPartitionEquiv 2 1 (by decide)).symm 2).1 =
        ((quadrantPartitionEquiv 2 1 (by decide)).symm 0).1 ∧
        ((quadrantPartitionEquiv 2 1 (by decide)).symm 2).2.1 ≠
        ((quadrantPartitionEquiv 2 1 (by decide)).symm 0).2.1 := by decide
    have hb : ((quadrantPartitionEquiv 2 1 (by decide)).symm 2).2.1.val ≠ 0 := by decide
    rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_right_of_eq_false (eq_false hb),
      Matrix.of_apply]
    have hp1 : ((quadrantPartitionEquiv 2 1 (by decide)).symm 2).1 = 0 := by decide
    refine (blockEntry_congr (st₆.T_buf ⟨1, by decide⟩).L hp1
      (show ((quadrantPartitionEquiv 2 1 (by decide)).symm 2).2.2 = 0 by decide)
      (show ((quadrantPartitionEquiv 2 1 (by decide)).symm 0).2.2 = 0 by decide)
      (xr' := ⟨0, by decide⟩) (xc' := ⟨0, by decide⟩) rfl rfl).trans ?_
    rw [hL_top, Matrix.neg_apply, subblockC_apply]
    decide
  refine ⟨hM_piv, by decide, by decide, ?_, hfused3⟩
  rw [hfused2_val, hMinv_20]; norm_num

end FusedUpDown

/-! ### 2. Strict Row Diagonal Dominance Sufficiency and `{2, 3, 4}`-Blocked Witnesses -/

section DiagDominantWitnesses

/-- Strict row diagonal dominance over `[NormedField K]` discharges `HasInvertiblePivotA` on every
binary block-partition tree `t : BlockTree` via Carlson--Markham Schur-complement stability. -/
theorem isStrictlyRowDiagDominant_hasInvertiblePivotA {K : Type*} [NormedField K] :
    ∀ (t : BlockTree) {M : Matrix t.toType t.toType K},
      M.IsStrictlyRowDiagDominant → HasInvertiblePivotA t M
  | .leaf _, _, hM => by
    rw [hasInvertiblePivotA_leaf]; exact hM.isUnit
  | .split l r, M, hM => by
    have hfb : Matrix.IsStrictlyRowDiagDominant
        (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) := by
      simpa [Matrix.fromBlocks_toBlocks] using hM
    rw [hasInvertiblePivotA_split]
    exact ⟨isStrictlyRowDiagDominant_hasInvertiblePivotA l hfb.of_fromBlocks₁₁,
      isStrictlyRowDiagDominant_hasInvertiblePivotA r hfb.schurComplement₁₁⟩

/-- Strict row diagonal dominance over `[NormedField K]` discharges `HasInvertiblePivotsAD` on every
binary block-partition tree `t : BlockTree` via two-sided Carlson--Markham stability. -/
theorem isStrictlyRowDiagDominant_hasInvertiblePivotsAD {K : Type*} [NormedField K] :
    ∀ (t : BlockTree) {M : Matrix t.toType t.toType K},
      M.IsStrictlyRowDiagDominant → HasInvertiblePivotsAD t M
  | .leaf _, _, hM => by
    rw [hasInvertiblePivotsAD_leaf]; exact hM.isUnit
  | .split l r, M, hM => by
    have hfb : Matrix.IsStrictlyRowDiagDominant
        (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) := by
      simpa [Matrix.fromBlocks_toBlocks] using hM
    rw [hasInvertiblePivotsAD_split]
    exact ⟨isStrictlyRowDiagDominant_hasInvertiblePivotsAD l hfb.of_fromBlocks₁₁,
      isStrictlyRowDiagDominant_hasInvertiblePivotsAD r hfb.of_fromBlocks₂₂,
      isStrictlyRowDiagDominant_hasInvertiblePivotsAD r hfb.schurComplement₁₁,
      isStrictlyRowDiagDominant_hasInvertiblePivotsAD l hfb.schurComplement₂₂⟩

/-- Strict row diagonal dominance over `[NormedField K]` discharges `HasDyadicInvertiblePivotsAD`
for any heterogeneous `2^k × 2^k` `BlockMatrix`. -/
theorem isStrictlyRowDiagDominant_hasDyadicInvertiblePivotsAD {k : ℕ} {sizes : Fin (2 ^ k) → ℕ}
    {K : Type*} [NormedField K] {M : BlockMatrix sizes sizes K}
    (hM : M.IsStrictlyRowDiagDominant) : HasDyadicInvertiblePivotsAD M := by
  rw [hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD]
  apply isStrictlyRowDiagDominant_hasInvertiblePivotsAD
  rwa [Matrix.reindex_apply, Matrix.isStrictlyRowDiagDominant_submatrix_equiv]

/-- Strict row diagonal dominance of `A : Matrix (Fin m) (Fin m) K` implies
`HasDyadicInvertiblePivotsAD (toBlockedMatrix m A)` under `{2, 3, 4}` blocking. -/
theorem isStrictlyRowDiagDominant_toBlockedMatrix {m : ℕ} {K : Type*} [NormedField K]
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsStrictlyRowDiagDominant) :
    HasDyadicInvertiblePivotsAD (toBlockedMatrix m A) := by
  apply isStrictlyRowDiagDominant_hasDyadicInvertiblePivotsAD
  rwa [toBlockedMatrix_def, Matrix.reindex_apply, Matrix.isStrictlyRowDiagDominant_submatrix_equiv]

/-- Any strictly row diagonally dominant matrix `A : Matrix (Fin m) (Fin m) K` over
`[NormedField K]` is inverted unconditionally by `runBlockedParallelInversion m A` using
`{2, 3, 4}` blocking. -/
theorem isStrictlyRowDiagDominant_runBlockedParallelInversion_eq_inv {m : ℕ} {K : Type*}
    [NormedField K] {A : Matrix (Fin m) (Fin m) K} (hA : A.IsStrictlyRowDiagDominant) :
    runBlockedParallelInversion m A = A⁻¹ :=
  runBlockedParallelInversion_eq_inv (isStrictlyRowDiagDominant_toBlockedMatrix hA)

/-- Canonical dense `m × m` real matrix with diagonal entries `m + 1` and all off-diagonal entries
equal to `1` (strictly nonzero off-diagonal entries for every `m ≥ 2`). -/
def denseDiagDomMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i = j then (m + 1 : ℝ) else 1

@[simp] theorem denseDiagDomMatrix_diag (m : ℕ) (i : Fin m) :
    denseDiagDomMatrix m i i = (m + 1 : ℝ) := by
  simp [denseDiagDomMatrix]

/-- Every off-diagonal entry of `denseDiagDomMatrix m` equals `1`. -/
theorem denseDiagDomMatrix_offDiag {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    denseDiagDomMatrix m i j = 1 := by
  simp [denseDiagDomMatrix, hne]

/-- `denseDiagDomMatrix m` is strictly row diagonally dominant for every `m : ℕ`. -/
theorem denseDiagDomMatrix_isStrictlyRowDiagDominant (m : ℕ) :
    (denseDiagDomMatrix m).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  rw [Matrix.offDiagRowSum_def, denseDiagDomMatrix_diag]
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖denseDiagDomMatrix m i j‖ =
      ((Finset.univ.erase i).card : ℝ) := by
    have h1 : ∀ j ∈ Finset.univ.erase i, ‖denseDiagDomMatrix m i j‖ = (1 : ℝ) := fun j hj => by
      rw [denseDiagDomMatrix_offDiag (Finset.ne_of_mem_erase hj).symm, norm_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hoff, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hnorm : ‖(m + 1 : ℝ)‖ = (m : ℝ) + 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
  rw [hnorm]
  have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  linarith

/-- Concrete `m = 9` intended-domain witness (`k = 2`, `4` heterogeneous blocks `[2, 2, 2, 3]`,
`7` barrier steps): `denseDiagDomMatrix 9` is dense off-diagonal, strictly row diagonally dominant,
satisfies `HasDyadicInvertiblePivotsAD`, and is inverted exactly by `runBlockedParallelInversion`.
-/
theorem witness9_blocking_parallel_inversion :
    numProvisionalSets 9 = 2 ∧
    numBlocks 9 = 4 ∧
    stepCount (numProvisionalSets 9) = 7 ∧
    List.ofFn (blockSizes 9) = [2, 2, 2, 3] ∧
    (∀ i j : Fin 9, i ≠ j → denseDiagDomMatrix 9 i j = 1) ∧
    (denseDiagDomMatrix 9).IsStrictlyRowDiagDominant ∧
    HasDyadicInvertiblePivotsAD (toBlockedMatrix 9 (denseDiagDomMatrix 9)) ∧
    runBlockedParallelInversion 9 (denseDiagDomMatrix 9) = (denseDiagDomMatrix 9)⁻¹ := by
  have hdom := denseDiagDomMatrix_isStrictlyRowDiagDominant 9
  have hpiv := isStrictlyRowDiagDominant_toBlockedMatrix hdom
  exact ⟨by decide, by decide, by decide, by decide, fun _ _ h => denseDiagDomMatrix_offDiag h,
    hdom, hpiv, runBlockedParallelInversion_eq_inv hpiv⟩

/-- Concrete `m = 15` intended-domain witness (`k = 2`, `4` heterogeneous `{3, 4}` blocks
`[3, 4, 4, 4]`, `7` barrier steps), exercising size-`4` diagonal blocks alongside size `3`. -/
theorem witness15_blocking_parallel_inversion :
    numProvisionalSets 15 = 2 ∧
    numBlocks 15 = 4 ∧
    stepCount (numProvisionalSets 15) = 7 ∧
    List.ofFn (blockSizes 15) = [3, 4, 4, 4] ∧
    (∀ i j : Fin 15, i ≠ j → denseDiagDomMatrix 15 i j = 1) ∧
    (denseDiagDomMatrix 15).IsStrictlyRowDiagDominant ∧
    HasDyadicInvertiblePivotsAD (toBlockedMatrix 15 (denseDiagDomMatrix 15)) ∧
    runBlockedParallelInversion 15 (denseDiagDomMatrix 15) = (denseDiagDomMatrix 15)⁻¹ := by
  have hdom := denseDiagDomMatrix_isStrictlyRowDiagDominant 15
  have hpiv := isStrictlyRowDiagDominant_toBlockedMatrix hdom
  exact ⟨by decide, by decide, by decide, by decide, fun _ _ h => denseDiagDomMatrix_offDiag h,
    hdom, hpiv, runBlockedParallelInversion_eq_inv hpiv⟩

/-- Concrete `m = 21` intended-domain witness from Table `\ref{tab:blocking}` (`k = 3`, `8`
heterogeneous blocks `[2, 2, 2, 3, 3, 3, 3, 3]`, `15` barrier steps matching
Table `\ref{tab:complete}`): `denseDiagDomMatrix 21` is dense off-diagonal, strictly row diagonally
dominant, satisfies `HasDyadicInvertiblePivotsAD`, and is inverted exactly by
`runBlockedParallelInversion 21`. -/
theorem witness21_blocking_parallel_inversion :
    numProvisionalSets 21 = 3 ∧
    numBlocks 21 = 8 ∧
    stepCount (numProvisionalSets 21) = 15 ∧
    List.ofFn (blockSizes 21) = [2, 2, 2, 3, 3, 3, 3, 3] ∧
    (∀ i j : Fin 21, i ≠ j → denseDiagDomMatrix 21 i j = 1) ∧
    (denseDiagDomMatrix 21).IsStrictlyRowDiagDominant ∧
    HasDyadicInvertiblePivotsAD (toBlockedMatrix 21 (denseDiagDomMatrix 21)) ∧
    runBlockedParallelInversion 21 (denseDiagDomMatrix 21) = (denseDiagDomMatrix 21)⁻¹ := by
  have hdom := denseDiagDomMatrix_isStrictlyRowDiagDominant 21
  have hpiv := isStrictlyRowDiagDominant_toBlockedMatrix hdom
  exact ⟨by decide, by decide, by decide, by decide, fun _ _ h => denseDiagDomMatrix_offDiag h,
    hdom, hpiv, runBlockedParallelInversion_eq_inv hpiv⟩

end DiagDominantWitnesses

end Papers.arxiv_2305_11103
