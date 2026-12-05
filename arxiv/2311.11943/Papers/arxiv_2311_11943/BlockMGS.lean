module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2311_11943.EncodingAndMDS
public import Papers.arxiv_2311_11943.SequentialMGS

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Block / Parallel Modified Gram-Schmidt and Block Row Projection

This module formalizes the Block / Parallel Modified Gram-Schmidt (BMGS / PBMGS) algorithm, its
unconditional matrix factorization, full-rank column unitarity, block row-projection identity, and
prefix-naturality / block-stabilization properties from Quang Minh Nguyen, Iain Weissburg, and
Haewon Jeong, *"Coded Computing for Fault-Tolerant Parallel QR Decomposition"*
(`arXiv:2311.11943v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.blockPanelIdx`, `blockMGSQ`, `blockMGSBarQ`, `blockMGSR`:
  panel index embedding and Block / Parallel Modified Gram-Schmidt iterates.
* `Papers.arxiv_2311_11943.isUpperTriangular_blockMGSR`, `blockMGSR_diag_nonneg`,
  `dotProduct_col_blockMGSQ_eq_zero`, `col_eq_blockMGS_decomp`, `blockMGS_mul_eq`:
  upper-triangularity, diagonal nonnegativity, orthogonality invariant, column decomposition, and
  unconditional exact factorization `A = blockMGSQ A b T * blockMGSR A b T`.
* `Papers.arxiv_2311_11943.isUnit_det_blockMGSR_of_linearIndependent`,
  `blockMGSR_diag_pos_of_linearIndependent`, `isUnitaryCols_blockMGSQ_of_linearIndependent`:
  full-rank invertibility, positive diagonal, and column unitarity of `blockMGSQ`.
* `Papers.arxiv_2311_11943.obs_parMGS_preserve_of_le`, `obs_parMGS_preserve`,
  `leftCols_blockMGSQ_of_le`, `topRows_leftCols_blockMGSR_of_le`, `leftCols_blockMGSQ_of_ge`,
  `topRows_blockMGSR_of_ge`, `row_blockMGSR_of_ge_mul`: block row-projection identity and
  prefix-naturality / block-stabilization lemmas.

## Source correspondence

* Section 3.1 (`sysmod.tex:104-117`) and Appendix B.2
  (`ex_article.tex:621-641, 698-705`, Algorithm B.2 `\label{alg: bmgs}`, Observation B.2
  `\label{parMGS_preserve}`, `\eqref{eq:parMGS_preserve}`): `blockPanelIdx`, `blockMGSQ`,
  `blockMGSBarQ`, `blockMGSR`, `isUpperTriangular_blockMGSR`, `blockMGS_mul_eq`,
  `isUnitaryCols_blockMGSQ_of_linearIndependent`, `obs_parMGS_preserve_of_le`,
  `obs_parMGS_preserve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11943

open scoped Matrix

/-! ### Block / Parallel Modified Gram-Schmidt and Block Row Projection -/

section BlockMGS

/-- Embedding of the `b` local indices `Fin b` into the `t`-th panel `[t * b, (t + 1) * b)` of
`Fin N` when `(t + 1) * b ≤ N`. -/
def blockPanelIdx (b : ℕ) {N : ℕ} (t : ℕ) (ht : (t + 1) * b ≤ N) (s : Fin b) : Fin N :=
  ⟨t * b + s.1, by have := s.2; nlinarith⟩

theorem blockPanelIdx_def (b : ℕ) {N : ℕ} (t : ℕ) (ht : (t + 1) * b ≤ N) (s : Fin b) :
    blockPanelIdx b t ht s = ⟨t * b + s.1, by have := s.2; nlinarith⟩ := by rfl

@[simp] theorem val_blockPanelIdx (b : ℕ) {N : ℕ} (t : ℕ) (ht : (t + 1) * b ≤ N) (s : Fin b) :
    (blockPanelIdx b t ht s).1 = t * b + s.1 := by rfl

/-- Any column index `k < (t + 1) * b` has panel-local offset `k - t * b < b`. -/
theorem blockPanelOffset_lt {k t b : ℕ} (h : k < (t + 1) * b) : k - t * b < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero k)
  · have := Nat.add_one_mul t b; omega

@[simp] private lemma add_lt_succ_mul (b t : ℕ) (s : Fin b) : t * b + s.1 < (t + 1) * b := by
  have := s.2; nlinarith

/-- Intermediate `Q^{(t)}` factor in Block / Parallel Modified Gram-Schmidt with block width `b`
after `t` block iterations on `A : Matrix (Fin M) (Fin N) ℝ`. -/
noncomputable def blockMGSQ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : ℕ) :
    ℕ → Matrix (Fin M) (Fin N) ℝ
  | 0 => A
  | t + 1 =>
    if ht : (t + 1) * b ≤ N then
      Matrix.of fun m j ↦
        let panelIn := (blockMGSQ A b t).submatrix id (blockPanelIdx b t ht)
        let barQ := seqMGSQ panelIn b
        if j.1 < t * b then blockMGSQ A b t m j
        else if hj : j.1 < (t + 1) * b then barQ m ⟨j.1 - t * b, blockPanelOffset_lt hj⟩
        else blockMGSQ A b t m j - (barQ * (barQᵀ * blockMGSQ A b t)) m j
    else blockMGSQ A b t

/-- Orthogonalized `M × b` active panel `barQ` produced during block step `t` of Block / Parallel
Modified Gram-Schmidt. -/
noncomputable def blockMGSBarQ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : ℕ) (t : ℕ) :
    Matrix (Fin M) (Fin b) ℝ :=
  if ht : (t + 1) * b ≤ N then
    seqMGSQ ((blockMGSQ A b t).submatrix id (blockPanelIdx b t ht)) b
  else 0

/-- Intermediate upper-triangular `R^{(t)}` factor in Block / Parallel Modified Gram-Schmidt with
block width `b` after `t` block iterations on `A : Matrix (Fin M) (Fin N) ℝ`. -/
noncomputable def blockMGSR {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : ℕ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 0
  | t + 1 =>
    if ht : (t + 1) * b ≤ N then
      Matrix.of fun i j ↦
        let panelIn := (blockMGSQ A b t).submatrix id (blockPanelIdx b t ht)
        let barQ := seqMGSQ panelIn b
        let diagR := seqMGSR panelIn b
        if hi : t * b ≤ i.1 ∧ i.1 < (t + 1) * b then
          let s_i : Fin b := ⟨i.1 - t * b, blockPanelOffset_lt hi.2⟩
          if j.1 < t * b then 0
          else if hj : j.1 < (t + 1) * b then
            diagR s_i ⟨j.1 - t * b, blockPanelOffset_lt hj⟩
          else (barQᵀ * blockMGSQ A b t) s_i j
        else blockMGSR A b t i j
    else blockMGSR A b t

@[simp] theorem blockMGSQ_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : ℕ) :
    blockMGSQ A b 0 = A := by rfl

@[simp] theorem blockMGSR_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : ℕ) :
    blockMGSR A b 0 = 0 := by rfl

theorem blockMGSQ_succ_of_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    (ht : (t + 1) * b ≤ N) :
    blockMGSQ A b (t + 1) =
      Matrix.of fun m j ↦
        let panelIn := (blockMGSQ A b t).submatrix id (blockPanelIdx b t ht)
        let barQ := seqMGSQ panelIn b
        if j.1 < t * b then blockMGSQ A b t m j
        else if hj : j.1 < (t + 1) * b then barQ m ⟨j.1 - t * b, blockPanelOffset_lt hj⟩
        else blockMGSQ A b t m j - (barQ * (barQᵀ * blockMGSQ A b t)) m j := by
  simp only [blockMGSQ, ht, ↓reduceDIte]

theorem blockMGSQ_succ_of_gt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    (ht : ¬ (t + 1) * b ≤ N) :
    blockMGSQ A b (t + 1) = blockMGSQ A b t := by
  simp only [blockMGSQ, ht, ↓reduceDIte]

theorem blockMGSBarQ_of_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    (ht : (t + 1) * b ≤ N) :
    blockMGSBarQ A b t = seqMGSQ ((blockMGSQ A b t).submatrix id (blockPanelIdx b t ht)) b := by
  simp only [blockMGSBarQ, ht, ↓reduceDIte]

theorem blockMGSBarQ_of_gt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    (ht : ¬ (t + 1) * b ≤ N) :
    blockMGSBarQ A b t = 0 := by
  simp only [blockMGSBarQ, ht, ↓reduceDIte]

theorem blockMGSR_succ_of_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    (ht : (t + 1) * b ≤ N) :
    blockMGSR A b (t + 1) =
      Matrix.of fun i j ↦
        let panelIn := (blockMGSQ A b t).submatrix id (blockPanelIdx b t ht)
        let barQ := seqMGSQ panelIn b
        let diagR := seqMGSR panelIn b
        if hi : t * b ≤ i.1 ∧ i.1 < (t + 1) * b then
          let s_i : Fin b := ⟨i.1 - t * b, blockPanelOffset_lt hi.2⟩
          if j.1 < t * b then 0
          else if hj : j.1 < (t + 1) * b then
            diagR s_i ⟨j.1 - t * b, blockPanelOffset_lt hj⟩
          else (barQᵀ * blockMGSQ A b t) s_i j
        else blockMGSR A b t i j := by
  simp only [blockMGSR, ht, ↓reduceDIte]

theorem blockMGSR_succ_of_gt {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    (ht : ¬ (t + 1) * b ≤ N) :
    blockMGSR A b (t + 1) = blockMGSR A b t := by
  simp only [blockMGSR, ht, ↓reduceDIte]

/-- Every iterate `blockMGSR A b t` of Block / Parallel MGS is upper triangular. -/
theorem isUpperTriangular_blockMGSR {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ) :
    (blockMGSR A b t).IsUpperTriangular := by
  induction t with
  | zero => intro _ _ _; simp
  | succ s ih =>
    intro i j hji
    by_cases hs : (s + 1) * b ≤ N
    · rw [blockMGSR_succ_of_le A b s hs]
      simp only [Matrix.of_apply]
      split_ifs with hi hj1 hj2
      · rfl
      · exact isUpperTriangular_seqMGSR _ b (show (⟨j.1 - s * b, _⟩ : Fin b) < ⟨i.1 - s * b, _⟩ by
          simp only [Fin.lt_def]; have : j.1 < i.1 := hji; omega)
      · exfalso; have : j.1 < i.1 := hji; omega
      · exact ih hji
    · rw [blockMGSR_succ_of_gt A b s hs]
      exact ih hji

/-- Diagonal entries of `blockMGSR A b t` are nonnegative at every block iteration `t`. -/
theorem blockMGSR_diag_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ) (k : Fin N) :
    0 ≤ blockMGSR A b t k k := by
  induction t with
  | zero => simp
  | succ s ih =>
    by_cases hs : (s + 1) * b ≤ N
    · rw [blockMGSR_succ_of_le A b s hs]
      simp only [Matrix.of_apply]
      by_cases hk : s * b ≤ k.1 ∧ k.1 < (s + 1) * b
      · have hnlt : ¬ k.1 < s * b := Nat.not_lt.mpr hk.1
        simp [hk, hnlt, seqMGSR_diag_nonneg]
      · simp [hk, ih]
    · rw [blockMGSR_succ_of_gt A b s hs]
      exact ih

/-- Orthogonality invariant of `blockMGSQ A b t`: columns in finalized blocks `< min (t * b) N` are
pairwise orthogonal and orthogonal to all unfinalized trailing columns. -/
theorem dotProduct_col_blockMGSQ_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ) :
    (∀ i j : Fin N, i ≠ j → i.1 < t * b → j.1 < t * b → (t * b ≤ N → True) →
      (∀ s < t, (s + 1) * b ≤ N) →
      dotProduct ((blockMGSQ A b t).col i) ((blockMGSQ A b t).col j) = 0) ∧
    (∀ i j : Fin N, i.1 < t * b → t * b ≤ j.1 →
      (∀ s < t, (s + 1) * b ≤ N) →
      dotProduct ((blockMGSQ A b t).col i) ((blockMGSQ A b t).col j) = 0) := by
  induction t with
  | zero =>
    refine ⟨fun i _ _ hi _ _ ↦ by simp at hi, fun i _ hi _ _ ↦ by simp at hi⟩
  | succ r ih =>
    have hstep : ((r + 1) * b ≤ N) → (∀ s < r, (s + 1) * b ≤ N) →
        (∀ i j : Fin N, i ≠ j → i.1 < (r + 1) * b → j.1 < (r + 1) * b →
          dotProduct ((blockMGSQ A b (r + 1)).col i) ((blockMGSQ A b (r + 1)).col j) = 0) ∧
        (∀ i j : Fin N, i.1 < (r + 1) * b → (r + 1) * b ≤ j.1 →
          dotProduct ((blockMGSQ A b (r + 1)).col i) ((blockMGSQ A b (r + 1)).col j) = 0) := by
      intro hr hprev
      let panelIn := (blockMGSQ A b r).submatrix id (blockPanelIdx b r hr)
      let barQ := seqMGSQ panelIn b
      have hcol_lt : ∀ i : Fin N, i.1 < r * b →
          (blockMGSQ A b (r + 1)).col i = (blockMGSQ A b r).col i := by
        intro i hi; ext m
        rw [Matrix.col_apply, blockMGSQ_succ_of_le A b r hr]
        simp [hi]
      have hcol_act : ∀ (i : Fin N) (hlo : r * b ≤ i.1) (hhi : i.1 < (r + 1) * b),
          (blockMGSQ A b (r + 1)).col i =
            barQ.col ⟨i.1 - r * b, by have := Nat.add_one_mul r b; omega⟩ := by
        intro i hlo hhi; ext m
        have hnlt : ¬ i.1 < r * b := Nat.not_lt.mpr hlo
        rw [Matrix.col_apply, blockMGSQ_succ_of_le A b r hr]
        simp [hnlt, hhi, barQ, panelIn]
      have hcol_gt : ∀ j : Fin N, (r + 1) * b ≤ j.1 →
          (blockMGSQ A b (r + 1)).col j = (blockMGSQ A b r).col j -
            ∑ s : Fin b, dotProduct (barQ.col s) ((blockMGSQ A b r).col j) • barQ.col s := by
        intro j hj; ext m
        have hnlt1 : ¬ j.1 < r * b := by have := Nat.add_one_mul r b; omega
        have hnlt2 : ¬ j.1 < (r + 1) * b := Nat.not_lt.mpr hj
        rw [Matrix.col_apply, blockMGSQ_succ_of_le A b r hr]
        simp only [Matrix.of_apply, hnlt1, ↓reduceIte, hnlt2, ↓reduceDIte,
          Matrix.col_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.transpose_apply, dotProduct, barQ, panelIn]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mul_comm]
      have horth_old_barQ : ∀ (i : Fin N), i.1 < r * b → ∀ s : Fin b,
          dotProduct ((blockMGSQ A b r).col i) (barQ.col s) = 0 := by
        intro i hi s
        refine (dotProduct_vec_seqMGS_eq_zero (fun u ↦ ?_) b).2 s
        exact ih.2 i (blockPanelIdx b r hr u) hi (by simp) hprev
      refine ⟨fun i j hij hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
      · by_cases hi0 : i.1 < r * b
        · rw [hcol_lt i hi0]
          by_cases hj0 : j.1 < r * b
          · rw [hcol_lt j hj0]
            exact ih.1 i j hij hi0 hj0 (fun _ ↦ trivial) hprev
          · rw [hcol_act j (Nat.not_lt.mp hj0) hj]
            exact horth_old_barQ i hi0 _
        · rw [hcol_act i (Nat.not_lt.mp hi0) hi]
          by_cases hj0 : j.1 < r * b
          · rw [hcol_lt j hj0, dotProduct_comm]
            exact horth_old_barQ j hj0 _
          · rw [hcol_act j (Nat.not_lt.mp hj0) hj]
            have hsne : (⟨i.1 - r * b, by have := Nat.add_one_mul r b; omega⟩ : Fin b) ≠
                ⟨j.1 - r * b, by have := Nat.add_one_mul r b; omega⟩ := by
              intro h; apply hij; ext
              have hval := congrArg Fin.val h
              dsimp at hval
              omega
            exact dotProduct_col_seqMGSQ_eq_zero panelIn hsne
      · rw [hcol_gt j hj]
        by_cases hi0 : i.1 < r * b
        · rw [hcol_lt i hi0, dotProduct_sub,
            ih.2 i j hi0 (by have := Nat.add_one_mul r b; omega) hprev]
          have hsum0 : dotProduct ((blockMGSQ A b r).col i)
              (∑ s : Fin b,
                dotProduct (barQ.col s) ((blockMGSQ A b r).col j) • barQ.col s) = 0 := by
            rw [dotProduct_sum]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            rw [dotProduct_smul, horth_old_barQ i hi0 s, smul_zero]
          rw [hsum0, sub_zero]
        · let s₀ : Fin b := ⟨i.1 - r * b, by have := Nat.add_one_mul r b; omega⟩
          rw [hcol_act i (Nat.not_lt.mp hi0) hi, dotProduct_sub, dotProduct_sum]
          rw [Finset.sum_eq_single s₀]
          · rw [dotProduct_smul, smul_eq_mul]
            by_cases hu : (seqMGSU panelIn s₀.1).col s₀ = 0
            · have hq0 : barQ.col s₀ = 0 := by
                change (seqMGSQ panelIn b).col s₀ = 0
                rw [col_seqMGSQ_of_gt panelIn s₀ s₀.2, col_seqMGSQ_succ_self, hu, smul_zero]
              simp [s₀, hq0]
            · have h1 : dotProduct (barQ.col s₀) (barQ.col s₀) = 1 :=
                dotProduct_col_seqMGSQ_self_eq_one panelIn hu
              rw [h1, mul_one, sub_self]
          · intro s _ hs
            rw [dotProduct_smul, dotProduct_col_seqMGSQ_eq_zero panelIn (Ne.symm hs), smul_zero]
          · simp
    refine ⟨fun i j hij hi hj _ hall ↦
        (hstep (hall r (Nat.lt_succ_self r)) (fun s hs ↦ hall s (Nat.lt_succ_of_lt hs))).1
          i j hij hi hj,
      fun i j hi hj hall ↦
        (hstep (hall r (Nat.lt_succ_self r)) (fun s hs ↦ hall s (Nat.lt_succ_of_lt hs))).2
          i j hi hj⟩

/-- Column decomposition invariant of Block / Parallel MGS after `t` block steps (`t * b ≤ N`). -/
theorem col_eq_blockMGS_decomp {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    (ht : t * b ≤ N) (j : Fin N) :
    A.col j =
      (if j.1 < t * b then 0 else (blockMGSQ A b t).col j) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < t * b),
          blockMGSR A b t i j • (blockMGSQ A b t).col i := by
  induction t with
  | zero => simp
  | succ r ih =>
    have hr : r * b ≤ N := by nlinarith
    rw [ih hr]
    let panelIn := (blockMGSQ A b r).submatrix id (blockPanelIdx b r ht)
    let barQ := seqMGSQ panelIn b
    let diagR := seqMGSR panelIn b
    have hprev_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < r * b),
        blockMGSR A b r i j • (blockMGSQ A b r).col i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < r * b),
        blockMGSR A b (r + 1) i j • (blockMGSQ A b (r + 1)).col i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hR : blockMGSR A b (r + 1) i j = blockMGSR A b r i j := by
        have hnot : ¬ (r * b ≤ i.1 ∧ i.1 < (r + 1) * b) := fun h ↦ by omega
        rw [blockMGSR_succ_of_le A b r ht]
        simp [hnot]
      have hQ : (blockMGSQ A b (r + 1)).col i = (blockMGSQ A b r).col i := by
        ext m
        rw [Matrix.col_apply, blockMGSQ_succ_of_le A b r ht]
        simp [hi]
      rw [hR, hQ]
    have hsplit_filt : Finset.univ.filter (fun i : Fin N ↦ i.1 < (r + 1) * b) =
        Finset.univ.filter (fun i : Fin N ↦ i.1 < r * b) ∪
          Finset.univ.image (blockPanelIdx b r ht) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hi
        by_cases hlt : i.1 < r * b
        · exact Or.inl hlt
        · exact Or.inr ⟨⟨i.1 - r * b, blockPanelOffset_lt hi⟩, by ext; simp; omega⟩
      · rintro (hlt | ⟨s, rfl⟩)
        · nlinarith
        · simp
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N ↦ i.1 < r * b))
        (Finset.univ.image (blockPanelIdx b r ht)) := by
      rw [Finset.disjoint_left]
      rintro i hi hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
      simp at hi
    have hinj : Function.Injective (blockPanelIdx b r ht) := fun s₁ s₂ h ↦ by
      ext; simpa using congrArg Fin.val h
    rw [hsplit_filt, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      ← hprev_sum]
    have hcol_act : ∀ s : Fin b,
        (blockMGSQ A b (r + 1)).col (blockPanelIdx b r ht s) = barQ.col s := by
      intro s; ext m
      rw [Matrix.col_apply, blockMGSQ_succ_of_le A b r ht]
      simp [barQ, panelIn]
    by_cases hj1 : j.1 < r * b
    · have hj2 : j.1 < (r + 1) * b := by nlinarith
      have hact0 : ∑ s : Fin b,
          blockMGSR A b (r + 1) (blockPanelIdx b r ht s) j •
            (blockMGSQ A b (r + 1)).col (blockPanelIdx b r ht s) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hR0 : blockMGSR A b (r + 1) (blockPanelIdx b r ht s) j = 0 := by
          rw [blockMGSR_succ_of_le A b r ht]
          simp [hj1]
        rw [hR0, zero_smul]
      simp [hj1, hj2, hact0]
    · by_cases hj2 : j.1 < (r + 1) * b
      · let s_j : Fin b := ⟨j.1 - r * b, blockPanelOffset_lt hj2⟩
        have hpanel_eq := seqMGS_mul_eq panelIn
        have hcol_eq : (blockMGSQ A b r).col j = ∑ s : Fin b, diagR s s_j • barQ.col s := by
          ext m
          have hj_idx : blockPanelIdx b r ht s_j = j := by ext; simp [s_j]; omega
          have h1 : (blockMGSQ A b r).col j m = panelIn m s_j := by
            simp [panelIn, ← hj_idx, Matrix.col_apply]
          rw [h1, hpanel_eq, Matrix.mul_apply]
          simp [Finset.sum_apply, mul_comm, Matrix.col_apply, barQ, diagR]
        have hact_eq : ∑ s : Fin b,
            blockMGSR A b (r + 1) (blockPanelIdx b r ht s) j •
              (blockMGSQ A b (r + 1)).col (blockPanelIdx b r ht s) =
          ∑ s : Fin b, diagR s s_j • barQ.col s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hcol_act s]
          congr 1
          rw [blockMGSR_succ_of_le A b r ht]
          simp [hj1, hj2, diagR, panelIn, s_j]
        simp only [hj1, hj2, ↓reduceIte, zero_add, hcol_eq, hact_eq]
        abel
      · have hact_eq : ∑ s : Fin b,
            blockMGSR A b (r + 1) (blockPanelIdx b r ht s) j •
              (blockMGSQ A b (r + 1)).col (blockPanelIdx b r ht s) =
          ∑ s : Fin b, dotProduct (barQ.col s) ((blockMGSQ A b r).col j) • barQ.col s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hcol_act s]
          congr 1
          rw [blockMGSR_succ_of_le A b r ht]
          simp [hj1, hj2, barQ, panelIn, Matrix.mul_apply, dotProduct, Matrix.col_apply]
        have hQ_gt : (blockMGSQ A b (r + 1)).col j = (blockMGSQ A b r).col j -
            ∑ s : Fin b, dotProduct (barQ.col s) ((blockMGSQ A b r).col j) • barQ.col s := by
          ext m
          rw [Matrix.col_apply, blockMGSQ_succ_of_le A b r ht]
          simp only [Matrix.of_apply, hj1, ↓reduceIte, hj2, ↓reduceDIte,
            Matrix.col_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mul_apply, Matrix.transpose_apply, dotProduct, barQ, panelIn]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mul_comm]
        simp only [hj1, hj2, ↓reduceIte, hact_eq, hQ_gt]
        abel

/-- Unconditional exact QR factorization `A = blockMGSQ A b T * blockMGSR A b T` of Block /
Parallel Modified Gram-Schmidt whenever `N = T * b`. -/
theorem blockMGS_mul_eq {M N T b : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (hN : N = T * b) :
    A = blockMGSQ A b T * blockMGSR A b T := by
  ext m j
  have hj : j.1 < T * b := hN ▸ j.2
  have hdecomp := congrFun (col_eq_blockMGS_decomp A b T (le_of_eq hN.symm) j) m
  have hfilt : Finset.univ.filter (fun i : Fin N ↦ i.1 < T * b) = Finset.univ := by
    ext i; simp [← hN]
  simp only [hj, ↓reduceIte, zero_add, hfilt] at hdecomp
  rw [Matrix.mul_apply]
  simpa [Finset.sum_apply, mul_comm, Matrix.col_apply] using hdecomp

/-- When the columns of `A` are linearly independent and `N = T * b`, `(blockMGSR A b T).det` is a
unit. -/
theorem isUnit_det_blockMGSR_of_linearIndependent {M N T b : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    (hA : LinearIndependent ℝ A.col) (hN : N = T * b) : IsUnit (blockMGSR A b T).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hsub : (blockMGSR A b T).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hAu : A.mulVec (u - v) = 0 := by
    conv_lhs => rw [blockMGS_mul_eq A hN]
    rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
  have hlin : ∑ j : Fin N, (u - v) j • A.col j = 0 := by
    ext m
    simpa [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm, Matrix.col_apply] using
      congrFun hAu m
  ext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA (u - v) hlin j)

/-- When the columns of `A` are linearly independent and `N = T * b`, every diagonal entry of
`blockMGSR A b T` is strictly positive. -/
theorem blockMGSR_diag_pos_of_linearIndependent {M N T b : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    (hA : LinearIndependent ℝ A.col) (hN : N = T * b) (k : Fin N) :
    0 < blockMGSR A b T k k := by
  have hdet : (blockMGSR A b T).det ≠ 0 :=
    (isUnit_det_blockMGSR_of_linearIndependent hA hN).ne_zero
  rw [(isUpperTriangular_blockMGSR A b T).det_eq_prod_diag Function.injective_id] at hdet
  have hne : blockMGSR A b T k k ≠ 0 := fun hk0 ↦
    hdet (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
  exact lt_of_le_of_ne (blockMGSR_diag_nonneg A b T k) (Ne.symm hne)

/-- Diagonal entries and columns inside finalized block `t < T` remain unchanged up to step `T`. -/
private lemma blockMGS_stabilize_of_lt {M N T b : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (hN : N = T * b) {t : ℕ} (ht : t < T) :
    let hle : (t + 1) * b ≤ N := by nlinarith
    ∀ s : Fin b,
      (blockMGSQ A b T).col (blockPanelIdx b t hle s) = (blockMGSBarQ A b t).col s ∧
      blockMGSR A b T (blockPanelIdx b t hle s) (blockPanelIdx b t hle s) =
        seqMGSR ((blockMGSQ A b t).submatrix id (blockPanelIdx b t hle)) b s s := by
  intro hle s
  let idx := blockPanelIdx b t hle s
  have hbase : (blockMGSQ A b (t + 1)).col idx = (blockMGSBarQ A b t).col s ∧
      blockMGSR A b (t + 1) idx idx =
        seqMGSR ((blockMGSQ A b t).submatrix id (blockPanelIdx b t hle)) b s s := by
    constructor
    · ext m
      rw [Matrix.col_apply, blockMGSQ_succ_of_le A b t hle, blockMGSBarQ_of_le A b t hle]
      simp [idx]
    · rw [blockMGSR_succ_of_le A b t hle]
      simp [idx]
  have hstep : ∀ u : ℕ, t + 1 ≤ u → u ≤ T →
      (blockMGSQ A b u).col idx = (blockMGSQ A b (t + 1)).col idx ∧
      blockMGSR A b u idx idx = blockMGSR A b (t + 1) idx idx := by
    intro u htu
    induction u, htu using Nat.le_induction with
    | base => intro _; exact ⟨rfl, rfl⟩
    | succ v htv ih =>
      intro hvT
      have hv_le : (v + 1) * b ≤ N := by nlinarith
      have hidx_lt : idx.1 < v * b := by
        simp only [idx, val_blockPanelIdx]
        have := s.2
        nlinarith
      have hn_band : ¬ (v * b ≤ idx.1 ∧ idx.1 < (v + 1) * b) := fun h ↦ by omega
      obtain ⟨hq, hr⟩ := ih (Nat.le_of_succ_le hvT)
      refine ⟨?_, ?_⟩
      · rw [← hq]; ext m
        rw [Matrix.col_apply, blockMGSQ_succ_of_le A b v hv_le]
        simp [hidx_lt]
      · rw [← hr, blockMGSR_succ_of_le A b v hv_le]
        simp [hn_band]
  obtain ⟨hq, hr⟩ := hstep T (Nat.succ_le_of_lt ht) (le_refl T)
  exact ⟨hq.trans hbase.1, hr.trans hbase.2⟩

/-- When the columns of `A` are linearly independent and `N = T * b`, `blockMGSQ A b T` has
orthonormal columns (`(blockMGSQ A b T).IsUnitaryCols`). -/
theorem isUnitaryCols_blockMGSQ_of_linearIndependent {M N T b : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    (hA : LinearIndependent ℝ A.col) (hN : N = T * b) : (blockMGSQ A b T).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  have hdot : ((blockMGSQ A b T)ᴴ * blockMGSQ A b T) i j =
      dotProduct ((blockMGSQ A b T).col i) ((blockMGSQ A b T).col j) := by
    simp [Matrix.mul_apply, dotProduct, Matrix.col_apply]
  rw [hdot, Matrix.one_apply]
  have hall : ∀ s < T, (s + 1) * b ≤ N := fun s hs ↦ by nlinarith
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · rw [Nat.mul_zero] at hN; subst hN; exact Fin.elim0 i
    · let t := i.1 / b
      have ht : t < T := by
        have hiN : i.1 < T * b := hN ▸ i.2
        exact (Nat.div_lt_iff_lt_mul hbpos).mpr hiN
      let s : Fin b := ⟨i.1 % b, Nat.mod_lt _ hbpos⟩
      have hle : (t + 1) * b ≤ N := by nlinarith
      have hidx : blockPanelIdx b t hle s = i := by
        ext
        simp only [val_blockPanelIdx, t, s]
        exact Nat.div_add_mod' i.1 b
      obtain ⟨hq, hr⟩ := blockMGS_stabilize_of_lt A hN ht s
      rw [hidx] at hq hr
      have hpos : 0 < seqMGSR ((blockMGSQ A b t).submatrix id (blockPanelIdx b t hle)) b s s := by
        rw [← hr]
        exact blockMGSR_diag_pos_of_linearIndependent hA hN i
      rw [congrFun (row_seqMGSR_of_gt _ s s.2) s, seqMGSR_succ_diag] at hpos
      rw [hq, blockMGSBarQ_of_le A b t hle]
      exact dotProduct_col_seqMGSQ_self_eq_one _ (colL2Norm_pos_iff.mp hpos)
  · simp only [hij, ↓reduceIte]
    exact (dotProduct_col_blockMGSQ_eq_zero A b T).1 i j hij (hN ▸ i.2) (hN ▸ j.2)
      (fun _ ↦ trivial) hall

/-- Unconditional block row-projection identity when `(t + 1) * b ≤ N`: at the end of block step
`t`, the `t`-th `b`-row panel of `blockMGSR A b (t + 1)` equals `(blockMGSBarQ A b t)ᵀ * A`. -/
theorem obs_parMGS_preserve_of_le {M N b t : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (ht : (t + 1) * b ≤ N) :
    (blockMGSR A b (t + 1)).submatrix (blockPanelIdx b t ht) id =
      (blockMGSBarQ A b t)ᵀ * A := by
  ext s j
  let panelIn := (blockMGSQ A b t).submatrix id (blockPanelIdx b t ht)
  let barQ := seqMGSQ panelIn b
  have hbarQ : blockMGSBarQ A b t = barQ := blockMGSBarQ_of_le A b t ht
  rw [hbarQ]
  have hrhs_dot : (barQᵀ * A) s j = dotProduct (barQ.col s) (A.col j) := by
    simp [Matrix.mul_apply, dotProduct, Matrix.col_apply]
  rw [hrhs_dot]
  have hrt : t * b ≤ N := by nlinarith
  have hall : ∀ u < t, (u + 1) * b ≤ N := fun u hu ↦ by nlinarith
  have horth_old : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < t * b),
      dotProduct (barQ.col s) ((blockMGSQ A b t).col i) = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [dotProduct_comm]
    refine (dotProduct_vec_seqMGS_eq_zero (fun u ↦ ?_) b).2 s
    exact (dotProduct_col_blockMGSQ_eq_zero A b t).2 i (blockPanelIdx b t ht u) hi (by simp) hall
  have hsum_zero : dotProduct (barQ.col s)
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < t * b),
        blockMGSR A b t i j • (blockMGSQ A b t).col i) = 0 := by
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [dotProduct_smul, horth_old i hi, smul_zero]
  rw [col_eq_blockMGS_decomp A b t hrt j, dotProduct_add, hsum_zero, add_zero]
  by_cases hj1 : j.1 < t * b
  · rw [Matrix.submatrix_apply, id_eq, blockMGSR_succ_of_le A b t ht]
    simp [hj1]
  · by_cases hj2 : j.1 < (t + 1) * b
    · let s_j : Fin b := ⟨j.1 - t * b, blockPanelOffset_lt hj2⟩
      have hlhs : blockMGSR A b (t + 1) (blockPanelIdx b t ht s) j =
          seqMGSR panelIn b s s_j := by
        rw [blockMGSR_succ_of_le A b t ht]
        simp [hj1, hj2, panelIn, s_j]
      simp only [Matrix.submatrix_apply, id_eq, hlhs, hj1, ↓reduceIte]
      rw [congrFun (row_seqMGSR_of_gt panelIn s s.2) s_j,
        (obs_seqMGS_preserve panelIn s).2, ← col_seqMGSQ_of_gt panelIn s s.2]
      have hj_idx : blockPanelIdx b t ht s_j = j := by ext; simp [s_j]; omega
      have hcol : (blockMGSQ A b t).col j = panelIn.col s_j := by
        ext m; simp [panelIn, ← hj_idx, Matrix.col_apply]
      rw [hcol]
      rfl
    · have hlhs : blockMGSR A b (t + 1) (blockPanelIdx b t ht s) j =
          dotProduct (barQ.col s) ((blockMGSQ A b t).col j) := by
        rw [blockMGSR_succ_of_le A b t ht]
        simp [hj1, hj2, barQ, panelIn, Matrix.mul_apply, dotProduct, Matrix.col_apply]
      simp [Matrix.submatrix_apply, hlhs, hj1]

/-- Block row-projection identity when `N = T * b` and `t < T`: the `t`-th `b`-row panel of
`blockMGSR A b (t + 1)` equals `(blockMGSBarQ A b t)ᵀ * A`. -/
theorem obs_parMGS_preserve {M N T b : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (hN : N = T * b)
    {t : ℕ} (ht : t < T) :
    (blockMGSR A b (t + 1)).submatrix (blockPanelIdx b t (by nlinarith)) id =
      (blockMGSBarQ A b t)ᵀ * A :=
  obs_parMGS_preserve_of_le A (by nlinarith)

/-- Prefix-naturality of `blockMGSQ` on the leading `n` columns when `n = T_sys * b` and
`t ≤ T_sys`. -/
theorem leftCols_blockMGSQ_of_le {M n d T_sys b : ℕ} (B : Matrix (Fin M) (Fin (n + d)) ℝ)
    (hn : n = T_sys * b) {t : ℕ} (ht : t ≤ T_sys) :
    leftCols (blockMGSQ B b t) = blockMGSQ (leftCols B) b t := by
  induction t with
  | zero => simp
  | succ s ih =>
    have hs_n : (s + 1) * b ≤ n := hn ▸ Nat.mul_le_mul_right b ht
    have hs_nd : (s + 1) * b ≤ n + d := by omega
    have ihQ := ih (Nat.le_of_succ_le ht)
    have hpanel : (blockMGSQ B b s).submatrix id (blockPanelIdx b s hs_nd) =
        (blockMGSQ (leftCols B) b s).submatrix id (blockPanelIdx b s hs_n) := by
      ext m u
      have hidx : blockPanelIdx b s hs_nd u = Fin.castAdd d (blockPanelIdx b s hs_n u) := by
        ext; simp
      simpa [hidx] using congrFun (congrFun ihQ m) (blockPanelIdx b s hs_n u)
    ext m j
    rw [leftCols_apply, blockMGSQ_succ_of_le B b s hs_nd,
      blockMGSQ_succ_of_le (leftCols B) b s hs_n]
    have hval : (Fin.castAdd d j).1 = j.1 := rfl
    simp only [Matrix.of_apply, hval, hpanel]
    split_ifs with hj1 hj2
    · simpa using congrFun (congrFun ihQ m) j
    · rfl
    · congr 1
      · simpa using congrFun (congrFun ihQ m) j
      · let barQ := seqMGSQ
          ((blockMGSQ (leftCols B) b s).submatrix id (blockPanelIdx b s hs_n)) b
        change (barQ * (barQᵀ * blockMGSQ B b s)) m (Fin.castAdd d j) =
          (barQ * (barQᵀ * blockMGSQ (leftCols B) b s)) m j
        rw [← leftCols_apply (barQ * (barQᵀ * blockMGSQ B b s)), leftCols_mul, leftCols_mul, ihQ]

/-- Prefix-naturality of the top-left `n × n` block of `blockMGSR` when `n = T_sys * b` and
`t ≤ T_sys`. -/
theorem topRows_leftCols_blockMGSR_of_le {M n d T_sys b : ℕ} (B : Matrix (Fin M) (Fin (n + d)) ℝ)
    (hn : n = T_sys * b) {t : ℕ} (ht : t ≤ T_sys) :
    (blockMGSR B b t).submatrix (Fin.castAdd d) (Fin.castAdd d) = blockMGSR (leftCols B) b t := by
  induction t with
  | zero => simp
  | succ s ih =>
    have hs_n : (s + 1) * b ≤ n := hn ▸ Nat.mul_le_mul_right b ht
    have hs_nd : (s + 1) * b ≤ n + d := by omega
    have ihQ := leftCols_blockMGSQ_of_le B hn (Nat.le_of_succ_le ht)
    have hpanel : (blockMGSQ B b s).submatrix id (blockPanelIdx b s hs_nd) =
        (blockMGSQ (leftCols B) b s).submatrix id (blockPanelIdx b s hs_n) := by
      ext m u
      have hidx : blockPanelIdx b s hs_nd u = Fin.castAdd d (blockPanelIdx b s hs_n u) := by
        ext; simp
      simpa [hidx] using congrFun (congrFun ihQ m) (blockPanelIdx b s hs_n u)
    ext i j
    rw [Matrix.submatrix_apply, blockMGSR_succ_of_le B b s hs_nd,
      blockMGSR_succ_of_le (leftCols B) b s hs_n]
    have hival : (Fin.castAdd d i).1 = i.1 := rfl
    have hjval : (Fin.castAdd d j).1 = j.1 := rfl
    simp only [Matrix.of_apply, hival, hjval, hpanel]
    split_ifs with hi hj1 hj2
    · rfl
    · rfl
    · let barQ := seqMGSQ
        ((blockMGSQ (leftCols B) b s).submatrix id (blockPanelIdx b s hs_n)) b
      let s_i : Fin b := ⟨i.1 - s * b, blockPanelOffset_lt hi.2⟩
      change (barQᵀ * blockMGSQ B b s) s_i (Fin.castAdd d j) =
        (barQᵀ * blockMGSQ (leftCols B) b s) s_i j
      rw [← leftCols_apply (barQᵀ * blockMGSQ B b s), leftCols_mul, ihQ]
    · exact congrFun (congrFun (ih (Nat.le_of_succ_le ht)) i) j

/-- Stabilization of the leading `n = T_sys * b` columns of `blockMGSQ` for all steps
`t ≥ T_sys`. -/
theorem leftCols_blockMGSQ_of_ge {M n d T_sys b : ℕ} (B : Matrix (Fin M) (Fin (n + d)) ℝ)
    (hn : n = T_sys * b) {t : ℕ} (ht : T_sys ≤ t) :
    leftCols (blockMGSQ B b t) = leftCols (blockMGSQ B b T_sys) := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ u hTu ih =>
    by_cases hu : (u + 1) * b ≤ n + d
    · ext m j
      have hj_lt : (Fin.castAdd d j).1 < u * b :=
        lt_of_lt_of_le (hn ▸ j.2) (Nat.mul_le_mul_right b hTu)
      rw [leftCols_apply, blockMGSQ_succ_of_le B b u hu]
      simp only [Matrix.of_apply, hj_lt, ↓reduceIte]
      simpa using congrFun (congrFun ih m) j
    · rw [blockMGSQ_succ_of_gt B b u hu, ih]

/-- Stabilization of the leading `n = T_sys * b` rows of `blockMGSR` for all steps `t ≥ T_sys`. -/
theorem topRows_blockMGSR_of_ge {M n d T_sys b : ℕ} (B : Matrix (Fin M) (Fin (n + d)) ℝ)
    (hn : n = T_sys * b) {t : ℕ} (ht : T_sys ≤ t) :
    topRows (blockMGSR B b t) = topRows (blockMGSR B b T_sys) := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ u hTu ih =>
    by_cases hu : (u + 1) * b ≤ n + d
    · ext i j
      have hi_lt : (Fin.castAdd d i).1 < u * b :=
        lt_of_lt_of_le (hn ▸ i.2) (Nat.mul_le_mul_right b hTu)
      have hnot : ¬ (u * b ≤ (Fin.castAdd d i).1 ∧ (Fin.castAdd d i).1 < (u + 1) * b) :=
        fun h ↦ not_lt_of_ge h.1 hi_lt
      rw [topRows_apply, blockMGSR_succ_of_le B b u hu]
      simp only [Matrix.of_apply, hnot, ↓reduceDIte]
      simpa using congrFun (congrFun ih i) j
    · rw [blockMGSR_succ_of_gt B b u hu, ih]

/-- Rows `i` with `t * b ≤ i.1` in `blockMGSR B b t` vanish identically. -/
theorem row_blockMGSR_of_ge_mul {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (b t : ℕ)
    {i : Fin N} (hi : t * b ≤ i.1) : blockMGSR B b t i = 0 := by
  induction t with
  | zero => rw [blockMGSR_zero]; rfl
  | succ u ih =>
    have hu_le : u * b ≤ i.1 := le_trans (Nat.mul_le_mul_right b (Nat.le_succ u)) hi
    by_cases hu : (u + 1) * b ≤ N
    · ext j
      have hnot : ¬ (u * b ≤ i.1 ∧ i.1 < (u + 1) * b) := fun h ↦ not_lt_of_ge hi h.2
      rw [blockMGSR_succ_of_le B b u hu]
      simpa [hnot] using congrFun (ih hu_le) j
    · rw [blockMGSR_succ_of_gt B b u hu, ih hu_le]

end BlockMGS

end Papers.arxiv_2311_11943
