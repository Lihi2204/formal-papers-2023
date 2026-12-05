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

public import Papers.arxiv_2305_11103.DyadicBlockTree
public import Papers.arxiv_2305_11103.ParallelSchedule

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Buffer Parallel State Machine and Barrier-Step Disjointness

This module formalizes the multi-buffer parallel execution model (`ProvisionalBuffer`,
`ParallelState`, `execStep`, `execStepsFrom`, `runParallelInversion`) and proves intra-step
thread-disjointness and read-after-write hazard freedom from Sections 5.3--5.4 of
R. Thiru Senthil, *"Blockwise inversion and algorithms for inverting large partitioned matrices"*
(`arXiv:2305.11103`), under standard Lean axioms.

## Main declarations

- **Multi-buffer parallel state machine (`Sections 5.3--5.4`)**:
  `ProvisionalBuffer`, `ProvisionalBuffer.zero`, `provisionalBuffer_blockCount_eq`,
  `ProvisionalBuffer.toBlockMatrixS`, `ParallelState`, `initParallelState`, `readSourceMatrix`,
  `diagInv1x1`, `upDownLevel`, `computeLRSLevel`, `applyArrows`, `execOp`, `execStep`,
  `execStep_preserves_nonTarget`, `execStepsFrom`, `execStepsFrom_add`, and
  `runParallelInversion`.
- **Thread-disjointness and hazard freedom (`Section 5.4`)**:
  `diagInv1x1_tasks_disjoint`, `upWriteRegion`, `downWriteRegion`, `diagARegion`, `diagDRegion`,
  `upDownLevel_write_disjoint`, `upDownLevel_write_disjoint_read`,
  `upDownLevel_unique_level_write`, `decodeStepOp_computeLRS_cid_gt_sid`,
  `computeLRSReadRegion`, and `computeLRS_tasks_disjoint`.

## Source correspondence

- `invertorarticleJCAM.tex`, Sections 5.3--5.4 (lines 818--1097):
  Table `\ref{tab:symbols}`, provisional buffer sets `T_1, ..., T_k`, barrier-step control via
  `stepid` (including pause/resume composition `execStepsFrom_add`), and thread memory-access
  disjointness (lines 1086--1096).

## Formalization Notes

None beyond the schedule decoding discrepancies documented in `ParallelSchedule`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

open Matrix

/-! ### 1. Multi-Buffer Parallel State Machine (`ParallelState`, `execStep`) -/

section StateMachine

/-- Inverse quadrant partition lookup for `A`-half indices (`b = 0`). -/
theorem qpe_eq_A {k j : ℕ} (hj : j < k) (i : Fin (2 ^ k))
    (h0 : ((quadrantPartitionEquiv k j hj).symm i).2.1.val = 0) :
    quadrantIdxA k j hj ((quadrantPartitionEquiv k j hj).symm i).1
      ((quadrantPartitionEquiv k j hj).symm i).2.2 = i := by
  let p := (quadrantPartitionEquiv k j hj).symm i
  have hp : p = (p.1, 0, p.2.2) := Prod.ext rfl (Prod.ext (Fin.ext h0) rfl)
  calc quadrantIdxA k j hj p.1 p.2.2 = quadrantPartitionEquiv k j hj (p.1, 0, p.2.2) := rfl
    _ = quadrantPartitionEquiv k j hj p := by rw [← hp]
    _ = i := (quadrantPartitionEquiv k j hj).apply_symm_apply i

/-- Inverse quadrant partition lookup for `D`-half indices (`b ≠ 0`). -/
theorem qpe_eq_D {k j : ℕ} (hj : j < k) (i : Fin (2 ^ k))
    (h1 : ((quadrantPartitionEquiv k j hj).symm i).2.1.val ≠ 0) :
    quadrantIdxD k j hj ((quadrantPartitionEquiv k j hj).symm i).1
      ((quadrantPartitionEquiv k j hj).symm i).2.2 = i := by
  let p := (quadrantPartitionEquiv k j hj).symm i
  have hp2 : p.2.1.val = 1 := by have hlt := p.2.1.isLt; have hne : p.2.1.val ≠ 0 := h1; omega
  have hp : p = (p.1, 1, p.2.2) := Prod.ext rfl (Prod.ext (Fin.ext hp2) rfl)
  calc quadrantIdxD k j hj p.1 p.2.2 = quadrantPartitionEquiv k j hj (p.1, 1, p.2.2) := rfl
    _ = quadrantPartitionEquiv k j hj p := by rw [← hp]
    _ = i := (quadrantPartitionEquiv k j hj).apply_symm_apply i

/-- Provisional buffer set `T_{j+1}` (`j : Fin k`), storing left products `L`, right products
`Rblk`, and Schur complements `(SD, SA)` across the `2^(k - j - 1)` subproblems at level `j`. -/
@[ext]
structure ProvisionalBuffer (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) (j : Fin k) (R : Type*) where
  /-- Left off-diagonal product blocks `L^l = -(D^l)⁻¹ C^l`. -/
  L : ∀ l : Fin (2 ^ (k - j.val - 1)),
    BlockMatrix (sizesD sizes j.val j.isLt l) (sizesA sizes j.val j.isLt l) R
  /-- Right off-diagonal product blocks `R^l = -(A^l)⁻¹ B^l`. -/
  Rblk : ∀ l : Fin (2 ^ (k - j.val - 1)),
    BlockMatrix (sizesA sizes j.val j.isLt l) (sizesD sizes j.val j.isLt l) R
  /-- Upper-left Schur complement blocks `S_D^l = A^l - B^l (D^l)⁻¹ C^l`. -/
  SD : ∀ l : Fin (2 ^ (k - j.val - 1)),
    BlockMatrix (sizesA sizes j.val j.isLt l) (sizesA sizes j.val j.isLt l) R
  /-- Lower-right Schur complement blocks `S_A^l = D^l - C^l (A^l)⁻¹ B^l`. -/
  SA : ∀ l : Fin (2 ^ (k - j.val - 1)),
    BlockMatrix (sizesD sizes j.val j.isLt l) (sizesD sizes j.val j.isLt l) R

/-- Zero-initialized provisional buffer set `T_{j+1}`. -/
def ProvisionalBuffer.zero (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) (j : Fin k) (R : Type*)
    [Zero R] : ProvisionalBuffer k sizes j R where
  L _ := 0; Rblk _ := 0; SD _ := 0; SA _ := 0

/-- Agreement between the total block counts of `ProvisionalBuffer` and `provisionalSpec`. -/
theorem provisionalBuffer_blockCount_eq (k : ℕ) (j : Fin k) :
    let spec := provisionalSpec k (j.val + 1)
    2 ^ (k - j.val - 1) * (2 ^ j.val * 2 ^ j.val) = spec.lrBlockRows * spec.blockCols ∧
    2 ^ (k - j.val - 1) * (2 * (2 ^ j.val * 2 ^ j.val)) = spec.sBlockRows * spec.blockCols := by
  have hj1 : 1 ≤ j.val + 1 := by omega
  have hlr := provisionalSpec_lrBlockRows hj1 j.isLt
  have hs := provisionalSpec_sBlockRows hj1 j.isLt
  simp only [provisionalSpec_def] at hlr hs ⊢
  have hsub : k - (j.val + 1) = k - j.val - 1 := by omega
  have hadd : (j.val + 1) - 1 = j.val := by omega
  rw [hsub, hadd] at hlr hs; rw [hadd]
  exact ⟨by rw [← mul_assoc, hlr], by calc 2 ^ (k - j.val - 1) * (2 * (2 ^ j.val * 2 ^ j.val))
    = (2 * 2 ^ (k - j.val - 1) * 2 ^ j.val) * 2 ^ j.val := by ring
    _ = 2 ^ k * 2 ^ j.val := by rw [hs]⟩

/-- Interpret `(SD, SA)` of a `ProvisionalBuffer` as a block-diagonal `BlockMatrix`. -/
def ProvisionalBuffer.toBlockMatrixS {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {j : Fin k}
    {R : Type*} [Zero R] (buf : ProvisionalBuffer k sizes j R) :
    BlockMatrix sizes sizes R :=
  Matrix.of fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ =>
    let p₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i₁
    let p₂ := (quadrantPartitionEquiv k j.val j.isLt).symm i₂
    if h : p₁.1 = p₂.1 ∧ p₁.2.1 = p₂.2.1 then
      if hb : p₁.2.1.val = 0 then
        have hi₁ := qpe_eq_A j.isLt i₁ hb
        have hi₂ : quadrantIdxA k j.val j.isLt p₁.1 p₂.2.2 = i₂ := by
          rw [h.1]; exact qpe_eq_A j.isLt i₂ (by rw [← h.2]; exact hb)
        buf.SD p₁.1 ⟨p₁.2.2, r₁.cast (congrArg sizes hi₁.symm)⟩
          ⟨p₂.2.2, r₂.cast (congrArg sizes hi₂.symm)⟩
      else
        have hi₁ := qpe_eq_D j.isLt i₁ hb
        have hi₂ : quadrantIdxD k j.val j.isLt p₁.1 p₂.2.2 = i₂ := by
          rw [h.1]; exact qpe_eq_D j.isLt i₂ (by rw [← h.2]; exact hb)
        buf.SA p₁.1 ⟨p₁.2.2, r₁.cast (congrArg sizes hi₁.symm)⟩
          ⟨p₂.2.2, r₂.cast (congrArg sizes hi₂.symm)⟩
    else 0

/-- Entrywise evaluation formula for `ProvisionalBuffer.toBlockMatrixS`. -/
theorem ProvisionalBuffer.toBlockMatrixS_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {j : Fin k}
    {R : Type*} [Zero R] (buf : ProvisionalBuffer k sizes j R)
    (x y : BlockIndex sizes) :
    buf.toBlockMatrixS x y =
      let p₁ := (quadrantPartitionEquiv k j.val j.isLt).symm x.1
      let p₂ := (quadrantPartitionEquiv k j.val j.isLt).symm y.1
      if h : p₁.1 = p₂.1 ∧ p₁.2.1 = p₂.2.1 then
        if hb : p₁.2.1.val = 0 then
          have hi₁ := qpe_eq_A j.isLt x.1 hb
          have hi₂ : quadrantIdxA k j.val j.isLt p₁.1 p₂.2.2 = y.1 := by
            rw [h.1]; exact qpe_eq_A j.isLt y.1 (by rw [← h.2]; exact hb)
          buf.SD p₁.1 ⟨p₁.2.2, x.2.cast (congrArg sizes hi₁.symm)⟩
            ⟨p₂.2.2, y.2.cast (congrArg sizes hi₂.symm)⟩
        else
          have hi₁ := qpe_eq_D j.isLt x.1 hb
          have hi₂ : quadrantIdxD k j.val j.isLt p₁.1 p₂.2.2 = y.1 := by
            rw [h.1]; exact qpe_eq_D j.isLt y.1 (by rw [← h.2]; exact hb)
          buf.SA p₁.1 ⟨p₁.2.2, x.2.cast (congrArg sizes hi₁.symm)⟩
            ⟨p₂.2.2, y.2.cast (congrArg sizes hi₂.symm)⟩
      else 0 := by
  rcases x with ⟨i₁, r₁⟩; rcases y with ⟨i₂, r₂⟩; rfl

/-- Congruence helper for indexed families of heterogeneous block matrices. -/
theorem blockEntry_congr {ι R : Type*} {n : ℕ} {f₁ f₂ : ι → Fin n → ℕ}
    (M : ∀ l : ι, BlockMatrix (f₁ l) (f₂ l) R) {l l' : ι} (hl : l = l')
    {r r' c c' : Fin n} (hr : r = r') (hc : c = c')
    {xr : Fin (f₁ l r)} {xr' : Fin (f₁ l' r')} (hxr : xr.val = xr'.val)
    {xc : Fin (f₂ l c)} {xc' : Fin (f₂ l' c')} (hxc : xc.val = xc'.val) :
    M l ⟨r, xr⟩ ⟨c, xc⟩ = M l' ⟨r', xr'⟩ ⟨c', xc'⟩ := by
  subst hl hr hc; congr 1
  · exact Sigma.ext rfl (heq_of_eq (Fin.ext hxr))
  · exact Sigma.ext rfl (heq_of_eq (Fin.ext hxc))

/-- Extracting `subblockA` from `buf.toBlockMatrixS` recovers `buf.SD l`. -/
theorem ProvisionalBuffer.toBlockMatrixS_subblockA {k : ℕ} {sizes : Fin (2 ^ k) → ℕ}
    {j : Fin k} {R : Type*} [Zero R] (buf : ProvisionalBuffer k sizes j R)
    (l : Fin (2 ^ (k - j.val - 1))) : subblockA buf.toBlockMatrixS j.val j.isLt l = buf.SD l := by
  ext ⟨r, hr⟩ ⟨c, hc⟩
  simp only [subblockA_apply, ProvisionalBuffer.toBlockMatrixS_apply]
  have hp₁ : (quadrantPartitionEquiv k j.val j.isLt).symm
      (quadrantIdxA k j.val j.isLt l r) = (l, 0, r) :=
    (quadrantPartitionEquiv k j.val j.isLt).left_inv (l, 0, r)
  have hp₂ : (quadrantPartitionEquiv k j.val j.isLt).symm
      (quadrantIdxA k j.val j.isLt l c) = (l, 0, c) :=
    (quadrantPartitionEquiv k j.val j.isLt).left_inv (l, 0, c)
  split_ifs with h1 h2
  · exact blockEntry_congr buf.SD (congrArg Prod.fst hp₁)
      (congrArg (Prod.snd ∘ Prod.snd) hp₁) (congrArg (Prod.snd ∘ Prod.snd) hp₂) rfl rfl
  · exfalso; apply h2; rw [hp₁]; rfl
  · exfalso; apply h1; rw [hp₁, hp₂]; exact ⟨rfl, rfl⟩

/-- Extracting `subblockD` from `buf.toBlockMatrixS` recovers `buf.SA l`. -/
theorem ProvisionalBuffer.toBlockMatrixS_subblockD {k : ℕ} {sizes : Fin (2 ^ k) → ℕ}
    {j : Fin k} {R : Type*} [Zero R] (buf : ProvisionalBuffer k sizes j R)
    (l : Fin (2 ^ (k - j.val - 1))) : subblockD buf.toBlockMatrixS j.val j.isLt l = buf.SA l := by
  ext ⟨r, hr⟩ ⟨c, hc⟩
  simp only [subblockD_apply, ProvisionalBuffer.toBlockMatrixS_apply]
  have hp₁ : (quadrantPartitionEquiv k j.val j.isLt).symm
      (quadrantIdxD k j.val j.isLt l r) = (l, 1, r) :=
    (quadrantPartitionEquiv k j.val j.isLt).left_inv (l, 1, r)
  have hp₂ : (quadrantPartitionEquiv k j.val j.isLt).symm
      (quadrantIdxD k j.val j.isLt l c) = (l, 1, c) :=
    (quadrantPartitionEquiv k j.val j.isLt).left_inv (l, 1, c)
  split_ifs with h1 h2
  · exfalso; rw [hp₁] at h2; simp at h2
  · exact blockEntry_congr buf.SA (congrArg Prod.fst hp₁)
      (congrArg (Prod.snd ∘ Prod.snd) hp₁) (congrArg (Prod.snd ∘ Prod.snd) hp₂) rfl rfl
  · exfalso; apply h1; rw [hp₁, hp₂]; exact ⟨rfl, rfl⟩

/-- Entries of `buf.toBlockMatrixS` across distinct `(l, b)` Schur blocks vanish. -/
theorem ProvisionalBuffer.toBlockMatrixS_partition_entry {k : ℕ} {sizes : Fin (2 ^ k) → ℕ}
    {j : Fin k} {R : Type*} [Zero R] (buf : ProvisionalBuffer k sizes j R)
    (l l' : Fin (2 ^ (k - (j.val + 1)))) (b b' : Fin 2) (r c : Fin (2 ^ ((j.val + 1) - 1)))
    (hr : Fin (sizes (provisionalSpec_block_partition k (j.val + 1) (by omega) j.isLt (l, b, r))))
    (hc : Fin (sizes (provisionalSpec_block_partition k (j.val + 1) (by omega) j.isLt
      (l', b', c)))) (hne : (l, b) ≠ (l', b')) : buf.toBlockMatrixS ⟨_, hr⟩ ⟨_, hc⟩ = 0 := by
  have heq : k - (j.val + 1) = k - j.val - 1 := by omega
  have hs₁ : (quadrantPartitionEquiv k j.val j.isLt).symm
      (provisionalSpec_block_partition k (j.val + 1) (by omega) j.isLt (l, b, r)) =
      (⟨l.val, by rw [← heq]; exact l.isLt⟩, b, r) :=
    (quadrantPartitionEquiv k j.val j.isLt).left_inv _
  have hs₂ : (quadrantPartitionEquiv k j.val j.isLt).symm
      (provisionalSpec_block_partition k (j.val + 1) (by omega) j.isLt (l', b', c)) =
      (⟨l'.val, by rw [← heq]; exact l'.isLt⟩, b', c) :=
    (quadrantPartitionEquiv k j.val j.isLt).left_inv _
  simp only [ProvisionalBuffer.toBlockMatrixS_apply]
  rw [dite_eq_right_of_eq_false (eq_false fun hand => by
    rw [hs₁, hs₂] at hand; apply hne
    exact Prod.ext (Fin.ext (congrArg Fin.val hand.1)) (Fin.ext (congrArg Fin.val hand.2)))]

/-- Complete multi-buffer state of the parallel blockwise inversion algorithm. -/
@[ext]
structure ParallelState (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) (R : Type*) where
  /-- Accumulating output inverse matrix buffer `M_{inv}`. -/
  M_inv : BlockMatrix sizes sizes R
  /-- Provisional buffer sets `T_1, ..., T_k` indexed by `j : Fin k`. -/
  T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R

/-- Initial zero-filled parallel state prior to `stepid = 1`. -/
def initParallelState (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) (R : Type*) [Zero R] :
    ParallelState k sizes R where
  M_inv := 0; T_buf j := ProvisionalBuffer.zero k sizes j R

/-- Resolve a `MatrixSource` (`M` or `T_cid.S`) to its block matrix view. -/
def readSourceMatrix {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Zero R]
    (st : ParallelState k sizes R) (M : BlockMatrix sizes sizes R) :
    MatrixSource → BlockMatrix sizes sizes R
  | .inputMatrix => M
  | .provisional cid =>
      if h : 1 ≤ cid ∧ cid ≤ k then (st.T_buf ⟨cid - 1, by omega⟩).toBlockMatrixS else 0

@[simp] theorem readSourceMatrix_input {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Zero R]
    (st : ParallelState k sizes R) (M : BlockMatrix sizes sizes R) :
    readSourceMatrix st M .inputMatrix = M := rfl

/-- Reading provisional source `.provisional cid` (`1 ≤ cid ≤ k`) returns `(T_{cid}).S`. -/
theorem readSourceMatrix_provisional {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [Zero R]
    (st : ParallelState k sizes R) (M : BlockMatrix sizes sizes R) {cid : ℕ}
    (hc1 : 1 ≤ cid) (hck : cid ≤ k) :
    readSourceMatrix st M (.provisional cid) = (st.T_buf ⟨cid - 1, by omega⟩).toBlockMatrixS := by
  simp [readSourceMatrix, hc1, hck]

/-- `◇` operation: invert the `2^k` `[1 × 1]` diagonal blocks `(i, i)` of `srcMat` into `M_inv`. -/
noncomputable def diagInv1x1 {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (srcMat M_inv : BlockMatrix sizes sizes R) : BlockMatrix sizes sizes R :=
  Matrix.of fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ =>
    if h : i₁ = i₂ then (blockGridEquiv.symm srcMat i₁ i₁)⁻¹ r₁ (r₂.cast (congrArg sizes h.symm))
    else M_inv ⟨i₁, r₁⟩ ⟨i₂, r₂⟩

/-- Entrywise evaluation formula for `diagInv1x1`. -/
theorem diagInv1x1_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (srcMat M_inv : BlockMatrix sizes sizes R) (x y : BlockIndex sizes) :
    diagInv1x1 srcMat M_inv x y =
      if h : x.1 = y.1 then
        (blockGridEquiv.symm srcMat x.1 x.1)⁻¹ x.2 (y.2.cast (congrArg sizes h.symm))
      else M_inv x y := by
  rcases x with ⟨i₁, r₁⟩; rcases y with ⟨i₂, r₂⟩; rfl

/-- `↑↓` update at level `j : Fin k`. -/
def upDownLevel {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (buf : ProvisionalBuffer k sizes j R)
    (M_inv : BlockMatrix sizes sizes R) : BlockMatrix sizes sizes R :=
  Matrix.of fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ =>
    let p₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i₁
    let p₂ := (quadrantPartitionEquiv k j.val j.isLt).symm i₂
    if h : p₁.1 = p₂.1 ∧ p₁.2.1 ≠ p₂.2.1 then
      if hb : p₁.2.1.val = 0 then
        have hb₂ : p₂.2.1.val ≠ 0 := by
          have := p₁.2.1.isLt; have := p₂.2.1.isLt; intro h0; apply h.2; exact Fin.ext (by omega)
        have hi₁ := qpe_eq_A j.isLt i₁ hb
        have hi₂ : quadrantIdxD k j.val j.isLt p₁.1 p₂.2.2 = i₂ := by
          rw [h.1]; exact qpe_eq_D j.isLt i₂ hb₂
        (buf.Rblk p₁.1 * subblockD M_inv j.val j.isLt p₁.1)
          ⟨p₁.2.2, r₁.cast (congrArg sizes hi₁.symm)⟩ ⟨p₂.2.2, r₂.cast (congrArg sizes hi₂.symm)⟩
      else
        have hb₂ : p₂.2.1.val = 0 := by
          have := p₁.2.1.isLt; have := p₂.2.1.isLt
          by_contra hne; apply h.2; exact Fin.ext (by omega)
        have hi₁ := qpe_eq_D j.isLt i₁ hb
        have hi₂ : quadrantIdxA k j.val j.isLt p₁.1 p₂.2.2 = i₂ := by
          rw [h.1]; exact qpe_eq_A j.isLt i₂ hb₂
        (buf.L p₁.1 * subblockA M_inv j.val j.isLt p₁.1)
          ⟨p₁.2.2, r₁.cast (congrArg sizes hi₁.symm)⟩ ⟨p₂.2.2, r₂.cast (congrArg sizes hi₂.symm)⟩
    else M_inv ⟨i₁, r₁⟩ ⟨i₂, r₂⟩

/-- Entrywise evaluation formula for `upDownLevel`. -/
theorem upDownLevel_apply {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (buf : ProvisionalBuffer k sizes j R)
    (M_inv : BlockMatrix sizes sizes R) (x y : BlockIndex sizes) :
    upDownLevel j buf M_inv x y =
      let p₁ := (quadrantPartitionEquiv k j.val j.isLt).symm x.1
      let p₂ := (quadrantPartitionEquiv k j.val j.isLt).symm y.1
      if h : p₁.1 = p₂.1 ∧ p₁.2.1 ≠ p₂.2.1 then
        if hb : p₁.2.1.val = 0 then
          have hb₂ : p₂.2.1.val ≠ 0 := by
            have := p₁.2.1.isLt; have := p₂.2.1.isLt; intro h0; apply h.2; exact Fin.ext (by omega)
          have hi₁ := qpe_eq_A j.isLt x.1 hb
          have hi₂ : quadrantIdxD k j.val j.isLt p₁.1 p₂.2.2 = y.1 := by
            rw [h.1]; exact qpe_eq_D j.isLt y.1 hb₂
          (buf.Rblk p₁.1 * subblockD M_inv j.val j.isLt p₁.1)
            ⟨p₁.2.2, x.2.cast (congrArg sizes hi₁.symm)⟩
            ⟨p₂.2.2, y.2.cast (congrArg sizes hi₂.symm)⟩
        else
          have hb₂ : p₂.2.1.val = 0 := by
            have := p₁.2.1.isLt; have := p₂.2.1.isLt
            by_contra hne; apply h.2; exact Fin.ext (by omega)
          have hi₁ := qpe_eq_D j.isLt x.1 hb
          have hi₂ : quadrantIdxA k j.val j.isLt p₁.1 p₂.2.2 = y.1 := by
            rw [h.1]; exact qpe_eq_A j.isLt y.1 hb₂
          (buf.L p₁.1 * subblockA M_inv j.val j.isLt p₁.1)
            ⟨p₁.2.2, x.2.cast (congrArg sizes hi₁.symm)⟩
            ⟨p₂.2.2, y.2.cast (congrArg sizes hi₂.symm)⟩
      else M_inv x y := by
  rcases x with ⟨i₁, r₁⟩; rcases y with ⟨i₂, r₂⟩; rfl

/-- `→ ← ~` computation at level `j : Fin k`. -/
def computeLRSLevel {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (srcMat M_inv : BlockMatrix sizes sizes R) : ProvisionalBuffer k sizes j R where
  L l := -(subblockD M_inv j.val j.isLt l * subblockC srcMat j.val j.isLt l)
  Rblk l := -(subblockA M_inv j.val j.isLt l * subblockB srcMat j.val j.isLt l)
  SD l := subblockA srcMat j.val j.isLt l +
    subblockB srcMat j.val j.isLt l *
      (-(subblockD M_inv j.val j.isLt l * subblockC srcMat j.val j.isLt l))
  SA l := subblockD srcMat j.val j.isLt l +
    subblockC srcMat j.val j.isLt l *
      (-(subblockA M_inv j.val j.isLt l * subblockB srcMat j.val j.isLt l))

@[simp] theorem computeLRSLevel_L {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (srcMat M_inv : BlockMatrix sizes sizes R) (l : Fin (2 ^ (k - j.val - 1))) :
    (computeLRSLevel j srcMat M_inv).L l =
      -(subblockD M_inv j.val j.isLt l * subblockC srcMat j.val j.isLt l) := rfl

@[simp] theorem computeLRSLevel_Rblk {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (srcMat M_inv : BlockMatrix sizes sizes R) (l : Fin (2 ^ (k - j.val - 1))) :
    (computeLRSLevel j srcMat M_inv).Rblk l =
      -(subblockA M_inv j.val j.isLt l * subblockB srcMat j.val j.isLt l) := rfl

@[simp] theorem computeLRSLevel_SD {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (srcMat M_inv : BlockMatrix sizes sizes R) (l : Fin (2 ^ (k - j.val - 1))) :
    (computeLRSLevel j srcMat M_inv).SD l =
      subblockA srcMat j.val j.isLt l +
        subblockB srcMat j.val j.isLt l *
          (-(subblockD M_inv j.val j.isLt l * subblockC srcMat j.val j.isLt l)) := rfl

@[simp] theorem computeLRSLevel_SA {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (j : Fin k) (srcMat M_inv : BlockMatrix sizes sizes R) (l : Fin (2 ^ (k - j.val - 1))) :
    (computeLRSLevel j srcMat M_inv).SA l =
      subblockD srcMat j.val j.isLt l +
        subblockC srcMat j.val j.isLt l *
          (-(subblockA M_inv j.val j.isLt l * subblockB srcMat j.val j.isLt l)) := rfl

/-- Apply a list of `↑↓` arrow levels `arrows` sequentially to `M_inv`. -/
def applyArrows {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R) (arrows : List ℕ)
    (M_inv : BlockMatrix sizes sizes R) : BlockMatrix sizes sizes R :=
  arrows.foldl (fun acc lvl =>
    if h : 1 ≤ lvl ∧ lvl ≤ k then
      upDownLevel ⟨lvl - 1, by omega⟩ (T_buf ⟨lvl - 1, by omega⟩) acc
    else acc) M_inv

@[simp] theorem applyArrows_nil {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R) (M_inv : BlockMatrix sizes sizes R) :
    applyArrows T_buf [] M_inv = M_inv := rfl

/-- Head-step evaluation formula for `applyArrows` on `a :: as`. -/
theorem applyArrows_cons {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R) (a : ℕ) (as : List ℕ)
    (M_inv : BlockMatrix sizes sizes R) :
    applyArrows T_buf (a :: as) M_inv =
      applyArrows T_buf as
        (if h : 1 ≤ a ∧ a ≤ k then
          upDownLevel ⟨a - 1, by omega⟩ (T_buf ⟨a - 1, by omega⟩) M_inv
        else M_inv) := rfl

/-- Concatenation law for sequential arrow updates `applyArrows`. -/
theorem applyArrows_append {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R) (as bs : List ℕ)
    (M_inv : BlockMatrix sizes sizes R) :
    applyArrows T_buf (as ++ bs) M_inv = applyArrows T_buf bs (applyArrows T_buf as M_inv) :=
  List.foldl_append

/-- Evaluation of `applyArrows` on a valid singleton `[lvl]`. -/
theorem applyArrows_singleton_of_mem {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (T_buf : ∀ j : Fin k, ProvisionalBuffer k sizes j R) {lvl : ℕ}
    (hl1 : 1 ≤ lvl) (hlk : lvl ≤ k) (M_inv : BlockMatrix sizes sizes R) :
    applyArrows T_buf [lvl] M_inv =
      upDownLevel ⟨lvl - 1, by omega⟩ (T_buf ⟨lvl - 1, by omega⟩) M_inv := by
  simp [applyArrows, hl1, hlk]

/-- Execute a single decoded `StepOp` on `ParallelState`. -/
noncomputable def execOp {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (op : StepOp) (st : ParallelState k sizes R) :
    ParallelState k sizes R :=
  match op with
  | .diagAndUpDown src arrows =>
      { st with
        M_inv := applyArrows st.T_buf arrows (diagInv1x1 (readSourceMatrix st M src) st.M_inv) }
  | .computeLRS src sid =>
      if h : 1 ≤ sid ∧ sid ≤ k then
        let j : Fin k := ⟨sid - 1, by omega⟩
        let buf := computeLRSLevel j (readSourceMatrix st M src) st.M_inv
        { st with T_buf := fun i => if hi : i = j then hi ▸ buf else st.T_buf i }
      else st

/-- Evaluation of `execOp` on `.diagAndUpDown src arrows`. -/
@[simp] theorem execOp_diagAndUpDown {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (src : MatrixSource) (arrows : List ℕ)
    (st : ParallelState k sizes R) :
    execOp M (.diagAndUpDown src arrows) st =
      { st with
        M_inv := applyArrows st.T_buf arrows (diagInv1x1 (readSourceMatrix st M src) st.M_inv) } :=
  rfl

/-- Evaluation of `execOp` on `.computeLRS src sid`. -/
theorem execOp_computeLRS {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (src : MatrixSource) (sid : ℕ)
    (st : ParallelState k sizes R) :
    execOp M (.computeLRS src sid) st =
      if h : 1 ≤ sid ∧ sid ≤ k then
        let j : Fin k := ⟨sid - 1, by omega⟩
        let buf := computeLRSLevel j (readSourceMatrix st M src) st.M_inv
        { st with T_buf := fun i => if hi : i = j then hi ▸ buf else st.T_buf i }
      else st := rfl

/-- Execute step `s` (`stepid = s`) of the parallel schedule on `st`. -/
noncomputable def execStep (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (s : ℕ) (st : ParallelState k sizes R) :
    ParallelState k sizes R :=
  execOp M (decodeStepOp k s) st

/-- Definitional formula for `execStep`. -/
theorem execStep_def (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (s : ℕ) (st : ParallelState k sizes R) :
    execStep k sizes M s st = execOp M (decodeStepOp k s) st := rfl

/-- Frame property: `execStep` leaves all non-target buffers unchanged. -/
theorem execStep_preserves_nonTarget (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (s : ℕ) (st : ParallelState k sizes R) :
    (∀ j : Fin k, stepTarget (decodeStepOp k s) ≠ .provisional (j.val + 1) →
      (execStep k sizes M s st).T_buf j = st.T_buf j) ∧
    (stepTarget (decodeStepOp k s) ≠ .invMatrix → (execStep k sizes M s st).M_inv = st.M_inv) := by
  rw [execStep_def]; cases hop : decodeStepOp k s with
  | diagAndUpDown src arrows => exact ⟨fun _ _ => rfl, fun h => False.elim (h rfl)⟩
  | computeLRS src sid =>
    dsimp [execOp]; split_ifs with h
    · refine ⟨fun j hj => ?_, fun _ => rfl⟩; dsimp only
      have hne : j ≠ ⟨sid - 1, by omega⟩ := fun hjeq => hj (by
        have hv := congrArg Fin.val hjeq; rw [show j.val + 1 = sid by dsimp at hv; omega]; rfl)
      simp [hne]
    · exact ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- Execute `count` consecutive steps starting at `start`. -/
noncomputable def execStepsFrom (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) : ℕ → ℕ → ParallelState k sizes R → ParallelState k sizes R
  | _, 0, st => st
  | start, n + 1, st => execStepsFrom k sizes M (start + 1) n (execStep k sizes M start st)

@[simp] theorem execStepsFrom_zero (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (start : ℕ) (st : ParallelState k sizes R) :
    execStepsFrom k sizes M start 0 st = st := rfl

/-- Single-step unfolding formula for `execStepsFrom`. -/
theorem execStepsFrom_succ (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (start n : ℕ) (st : ParallelState k sizes R) :
    execStepsFrom k sizes M start (n + 1) st =
      execStepsFrom k sizes M (start + 1) n (execStep k sizes M start st) := rfl

/-- Checkpoint/restart composition law: splitting execution at any barrier step `start + m` yields
the identical `ParallelState`. -/
theorem execStepsFrom_add (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) :
    ∀ (m n start : ℕ) (st : ParallelState k sizes R),
      execStepsFrom k sizes M start (m + n) st =
        execStepsFrom k sizes M (start + m) n (execStepsFrom k sizes M start m st)
  | 0, n, start, st => by simp [execStepsFrom_zero]
  | m + 1, n, start, st => by
    rw [show m + 1 + n = (m + n) + 1 by omega, execStepsFrom_succ, execStepsFrom_succ,
      execStepsFrom_add k sizes M m n (start + 1), show start + (m + 1) = (start + 1) + m by omega]

/-- Full parallel blockwise inversion run from `stepid = 1` through `stepid = stepCount k`. -/
noncomputable def runParallelInversion (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) : ParallelState k sizes R :=
  execStepsFrom k sizes M 1 (stepCount k) (initParallelState k sizes R)

/-- Definitional formula for `runParallelInversion`. -/
theorem runParallelInversion_def (k : ℕ) (sizes : Fin (2 ^ k) → ℕ) {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) :
    runParallelInversion k sizes M =
      execStepsFrom k sizes M 1 (stepCount k) (initParallelState k sizes R) := rfl

end StateMachine

/-! ### 2. Parallel Thread-Disjointness and Hazard Freedom (Section 5.4) -/

section Disjointness

/-- Distinct `◇` (`diagInv1x1`) tasks write to disjoint diagonal block coordinates `(i, i)`. -/
theorem diagInv1x1_tasks_disjoint {k : ℕ} {i₁ i₂ : Fin (2 ^ k)} (hne : i₁ ≠ i₂) :
    (i₁, i₁) ≠ (i₂, i₂) := fun h => hne (congrArg Prod.fst h)

/-- Block-coordinate write region `(A^l, D^l)` of the `↑` update for subproblem `l` at level `j`. -/
def upWriteRegion {k : ℕ} (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    Set (Fin (2 ^ k) × Fin (2 ^ k)) :=
  { p | ∃ r c : Fin (2 ^ j.val),
    p = (quadrantIdxA k j.val j.isLt l r, quadrantIdxD k j.val j.isLt l c) }

/-- Block-coordinate write region `(D^l, A^l)` of the `↓` update for subproblem `l` at level `j`. -/
def downWriteRegion {k : ℕ} (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    Set (Fin (2 ^ k) × Fin (2 ^ k)) :=
  { p | ∃ r c : Fin (2 ^ j.val),
    p = (quadrantIdxD k j.val j.isLt l r, quadrantIdxA k j.val j.isLt l c) }

/-- Diagonal block-coordinate region `(A^l, A^l)` for subproblem `l` at level `j`. -/
def diagARegion {k : ℕ} (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    Set (Fin (2 ^ k) × Fin (2 ^ k)) :=
  { p | ∃ r c : Fin (2 ^ j.val),
    p = (quadrantIdxA k j.val j.isLt l r, quadrantIdxA k j.val j.isLt l c) }

/-- Diagonal block-coordinate region `(D^l, D^l)` for subproblem `l` at level `j`. -/
def diagDRegion {k : ℕ} (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    Set (Fin (2 ^ k) × Fin (2 ^ k)) :=
  { p | ∃ r c : Fin (2 ^ j.val),
    p = (quadrantIdxD k j.val j.isLt l r, quadrantIdxD k j.val j.isLt l c) }

/-- Write-write disjointness of parallel `↑` and `↓` tasks within a single level `j`. -/
theorem upDownLevel_write_disjoint {k : ℕ} (j : Fin k) {l₁ l₂ : Fin (2 ^ (k - j.val - 1))} :
    Disjoint (upWriteRegion j l₁) (downWriteRegion j l₂) ∧
    (l₁ ≠ l₂ → Disjoint (upWriteRegion j l₁) (upWriteRegion j l₂)) ∧
    (l₁ ≠ l₂ → Disjoint (downWriteRegion j l₁) (downWriteRegion j l₂)) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun hne => Set.disjoint_left.mpr ?_,
    fun hne => Set.disjoint_left.mpr ?_⟩
  · rintro ⟨_, _⟩ ⟨r₁, _, h1⟩ ⟨r₂, _, h2⟩
    exact quadrantIdxA_ne_quadrantIdxD j.isLt l₁ l₂ r₁ r₂
      ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
  · rintro ⟨_, _⟩ ⟨r₁, _, h1⟩ ⟨r₂, _, h2⟩
    exact hne (quadrantIdxA_inj j.isLt ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))).1
  · rintro ⟨_, _⟩ ⟨r₁, _, h1⟩ ⟨r₂, _, h2⟩
    exact hne (quadrantIdxD_inj j.isLt ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))).1

/-- Read-write hazard freedom of `upDownLevel` at level `j`: off-diagonal write regions are
disjoint from all `M_inv` diagonal read regions `diagARegion` and `diagDRegion`. -/
theorem upDownLevel_write_disjoint_read {k : ℕ} (j : Fin k)
    (l₁ l₂ : Fin (2 ^ (k - j.val - 1))) :
    Disjoint (upWriteRegion j l₁) (diagARegion j l₂) ∧
    Disjoint (upWriteRegion j l₁) (diagDRegion j l₂) ∧
    Disjoint (downWriteRegion j l₁) (diagARegion j l₂) ∧
    Disjoint (downWriteRegion j l₁) (diagDRegion j l₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Set.disjoint_left]
  · rintro ⟨_, _⟩ ⟨_, c₁, h1⟩ ⟨_, c₂, h2⟩
    exact (quadrantIdxA_ne_quadrantIdxD j.isLt l₂ l₁ c₂ c₁).symm
      ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
  · rintro ⟨_, _⟩ ⟨r₁, _, h1⟩ ⟨r₂, _, h2⟩
    exact quadrantIdxA_ne_quadrantIdxD j.isLt l₁ l₂ r₁ r₂
      ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
  · rintro ⟨_, _⟩ ⟨r₁, _, h1⟩ ⟨r₂, _, h2⟩
    exact (quadrantIdxA_ne_quadrantIdxD j.isLt l₂ l₁ r₂ r₁).symm
      ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
  · rintro ⟨_, _⟩ ⟨_, c₁, h1⟩ ⟨_, c₂, h2⟩
    exact quadrantIdxA_ne_quadrantIdxD j.isLt l₁ l₂ c₁ c₂
      ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))

private theorem testBit_eq_of_div_two_pow_eq {x y m b : ℕ} (hdiv : x / 2 ^ m = y / 2 ^ m)
    (hb : m ≤ b) : x.testBit b = y.testBit b := by
  have hsplit : 2 ^ b = 2 ^ m * 2 ^ (b - m) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

/-- Every off-diagonal block pair `(i₁, i₂)` (`i₁ ≠ i₂`) is written at the unique merge level
`j = Nat.log 2 (i₁ ^^^ i₂)`. -/
theorem upDownLevel_unique_level_write {k : ℕ} {i₁ i₂ : Fin (2 ^ k)} (hne : i₁ ≠ i₂)
    (j : Fin k) (l : Fin (2 ^ (k - j.val - 1)))
    (hin : (i₁, i₂) ∈ upWriteRegion j l ∪ downWriteRegion j l) :
    j.val = Nat.log 2 (i₁.val ^^^ i₂.val) := by
  have hxor_pos : 0 < i₁.val ^^^ i₂.val := by
    by_contra h0; exact hne (Fin.ext (xor_eq_zero_iff.mp (by omega)))
  have helper : ∀ (r c : Fin (2 ^ j.val)),
      let x := (2 * l.val) * 2 ^ j.val + r.val
      let y := (2 * l.val + 1) * 2 ^ j.val + c.val
      2 ^ j.val ≤ x ^^^ y ∧ x ^^^ y < 2 ^ (j.val + 1) := by
    intro r c x y
    have hxdiv : x / 2 ^ (j.val + 1) = l.val := by
      have hx : x = l.val * 2 ^ (j.val + 1) + r.val := by dsimp [x]; rw [Nat.pow_succ]; ring
      have hr : r.val < 2 ^ (j.val + 1) :=
        lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      rw [hx, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hydiv : y / 2 ^ (j.val + 1) = l.val := by
      have hy : y = l.val * 2 ^ (j.val + 1) + (2 ^ j.val + c.val) := by
        dsimp [y]; rw [Nat.pow_succ]; ring
      have hc : 2 ^ j.val + c.val < 2 ^ (j.val + 1) := by rw [two_pow_succ_eq_twice]; omega
      rw [hy, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.add_zero]
    have hlt : x ^^^ y < 2 ^ (j.val + 1) := by
      refine Nat.lt_pow_two_of_testBit _ fun b hb => ?_
      rw [Nat.testBit_xor, testBit_eq_of_div_two_pow_eq (hxdiv.trans hydiv.symm) hb]
      exact Bool.xor_self _
    have hbitx : x.testBit j.val = false := by
      have hx' : x / 2 ^ j.val = 2 * l.val := by
        dsimp [x]; rw [Nat.mul_comm (2 * l.val), Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hx', Nat.one_and_eq_mod_two]
    have hbity : y.testBit j.val = true := by
      have hy' : y / 2 ^ j.val = 2 * l.val + 1 := by
        dsimp [y]; rw [Nat.mul_comm (2 * l.val + 1), Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt c.isLt, Nat.add_zero]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hy', Nat.one_and_eq_mod_two]
    exact ⟨Nat.ge_two_pow_of_testBit (by rw [Nat.testBit_xor, hbitx, hbity]; rfl), hlt⟩
  have hbounds : 2 ^ j.val ≤ i₁.val ^^^ i₂.val ∧ i₁.val ^^^ i₂.val < 2 ^ (j.val + 1) := by
    rcases hin with ⟨r, c, h⟩ | ⟨r, c, h⟩
    · have hi₁ : i₁.val = (quadrantIdxA k j.val j.isLt l r).val := congrArg (Fin.val ∘ Prod.fst) h
      have hi₂ : i₂.val = (quadrantIdxD k j.val j.isLt l c).val := congrArg (Fin.val ∘ Prod.snd) h
      rw [hi₁, hi₂, quadrantIdxA_val, quadrantIdxD_val]; exact helper r c
    · have hi₁ : i₁.val = (quadrantIdxD k j.val j.isLt l r).val := congrArg (Fin.val ∘ Prod.fst) h
      have hi₂ : i₂.val = (quadrantIdxA k j.val j.isLt l c).val := congrArg (Fin.val ∘ Prod.snd) h
      rw [hi₁, hi₂, quadrantIdxD_val, quadrantIdxA_val, Nat.xor_comm]; exact helper c r
  exact ((Nat.log_eq_iff (Or.inr ⟨by decide, hxor_pos.ne'⟩)).mpr hbounds).symm

/-- Whenever `computeLRS` reads from a provisional buffer `T_{cid}` and writes to `T_{sid}`,
strictly `sid < cid`, guaranteeing source-target buffer disjointness. -/
theorem decodeStepOp_computeLRS_cid_gt_sid {k s cid sid : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k)
    (h : decodeStepOp k s = .computeLRS (.provisional cid) sid) : sid < cid := by
  rcases Nat.mod_two_eq_zero_or_one s with he | ho
  · have hev := decodeStepOp_even hs0 hs he; rw [h] at hev; injection hev with hsrc hsid; subst hsid
    by_cases hpow : s = 2 ^ bitTrailingZeros s
    · rw [show (if s = 2 ^ bitTrailingZeros s then MatrixSource.inputMatrix
          else .provisional (bitTrailingZeros (s - 2 ^ bitTrailingZeros s))) = .inputMatrix from
        by split_ifs; rfl] at hsrc
      cases hsrc
    · rw [show (if s = 2 ^ bitTrailingZeros s then MatrixSource.inputMatrix
          else .provisional (bitTrailingZeros (s - 2 ^ bitTrailingZeros s))) =
          .provisional (bitTrailingZeros (s - 2 ^ bitTrailingZeros s)) from
        by split_ifs; rfl] at hsrc
      cases hsrc
      have hpow_le : 2 ^ bitTrailingZeros s ≤ s :=
        Nat.ge_two_pow_of_testBit (testBit_bitTrailingZeros (by omega))
      have hsub_ne : s - 2 ^ bitTrailingZeros s ≠ 0 := by omega
      have hdvd := dvd_sub_pow_bitTrailingZeros hs0
      by_contra hle
      have hbit := (testBit_eq_of_dvd_two_pow (u := s - 2 ^ bitTrailingZeros s)
        (t := bitTrailingZeros s) (b := bitTrailingZeros (s - 2 ^ bitTrailingZeros s)) hdvd).1
        (Nat.le_of_not_lt hle)
      rw [testBit_bitTrailingZeros hsub_ne] at hbit; cases hbit
  · rw [decodeStepOp_odd hs0 hs ho] at h; cases h

/-- Full `2^{j+1} × 2^{j+1}` source block-coordinate footprint read by subproblem `l` in
`computeLRSLevel j`. -/
def computeLRSReadRegion {k : ℕ} (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    Set (Fin (2 ^ k) × Fin (2 ^ k)) :=
  diagARegion j l ∪ upWriteRegion j l ∪ downWriteRegion j l ∪ diagDRegion j l

/-- Complete intra-step disjointness and buffer separation for `computeLRS` (`→ ← ~`) steps. -/
theorem computeLRS_tasks_disjoint {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k)
    {src : MatrixSource} {sid : ℕ} (h : decodeStepOp k s = .computeLRS src sid) :
    (1 ≤ sid ∧ sid ≤ k) ∧ (∀ cid, src = .provisional cid → sid < cid) ∧
    stepTarget (decodeStepOp k s) = .provisional sid ∧
    ∀ {j : Fin k} {l₁ l₂ : Fin (2 ^ (k - j.val - 1))}, l₁ ≠ l₂ →
      Disjoint (diagARegion j l₁ ∪ diagDRegion j l₁) (diagARegion j l₂ ∪ diagDRegion j l₂) ∧
      Disjoint (computeLRSReadRegion j l₁) (computeLRSReadRegion j l₂) := by
  have hbnd := decodeStepOp_provisional_bounds hs0 hs; rw [h] at hbnd
  refine ⟨hbnd.2, fun cid hcid => by subst hcid; exact decodeStepOp_computeLRS_cid_gt_sid hs0 hs h,
    by rw [h]; rfl, fun {j l₁ l₂} hne => ?_⟩
  have hmem : ∀ l (p : Fin (2 ^ k) × Fin (2 ^ k)), p ∈ computeLRSReadRegion j l →
      (∃ r, p.1 = quadrantIdxA k j.val j.isLt l r ∨ p.1 = quadrantIdxD k j.val j.isLt l r) := by
    rintro l ⟨a, b⟩ (((⟨r, _, hp⟩ | ⟨r, _, hp⟩) | ⟨r, _, hp⟩) | ⟨r, _, hp⟩) <;>
      [exact ⟨r, Or.inl (congrArg Prod.fst hp)⟩; exact ⟨r, Or.inl (congrArg Prod.fst hp)⟩;
       exact ⟨r, Or.inr (congrArg Prod.fst hp)⟩; exact ⟨r, Or.inr (congrArg Prod.fst hp)⟩]
  have hdisj : ∀ p ∈ computeLRSReadRegion j l₁, ∀ q ∈ computeLRSReadRegion j l₂, p ≠ q := by
    intro p hp q hq heq
    obtain ⟨r₁, hr₁⟩ := hmem l₁ p hp; obtain ⟨r₂, hr₂⟩ := hmem l₂ q hq
    have hf := congrArg Prod.fst heq
    rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
    · exact hne (quadrantIdxA_inj j.isLt (h1.symm.trans (hf.trans h2))).1
    · exact quadrantIdxA_ne_quadrantIdxD j.isLt l₁ l₂ r₁ r₂ (h1.symm.trans (hf.trans h2))
    · exact (quadrantIdxA_ne_quadrantIdxD j.isLt l₂ l₁ r₂ r₁).symm (h1.symm.trans (hf.trans h2))
    · exact hne (quadrantIdxD_inj j.isLt (h1.symm.trans (hf.trans h2))).1
  refine ⟨Set.disjoint_left.mpr fun p hp₁ hp₂ => hdisj p (by rcases hp₁ with h | h <;> tauto)
    p (by rcases hp₂ with h | h <;> tauto) rfl,
    Set.disjoint_left.mpr fun p hp₁ hp₂ => hdisj p hp₁ p hp₂ rfl⟩

end Disjointness

end Papers.arxiv_2305_11103
