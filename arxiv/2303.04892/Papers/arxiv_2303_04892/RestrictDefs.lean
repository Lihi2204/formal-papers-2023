module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Gadgets and Dyadic Elimination Constructions for Entry-Restricted Pivoting

Reusable block-matrix gadgets and multi-step Schur-lifting lemmas supporting the proof of
Theorem `\label{thm:restrict}` and Theorem `\label{thm:inform_restrict}` in
`Papers/arxiv_2303_04892/Restrict.lean` (`arXiv:2303.04892`):

1. **Multi-step partial complete pivoting (`PartialCP`)**: preservation of complete pivoting and
   nonsingularity across `p` leading elimination steps, together with `trailingSubmatrix`
   extraction.
2. **Padding and two-value lifting (`exists_padZeroOne`, `liftTwoValues`)**: embedding `{0, 1}`
   matrices into larger dimensions via `Matrix.geBlockDiagOne` and lifting `{0, 1}` to arbitrary
   two-element subsets `{s₁, s₂} ⊆ ℝ` (`s₁ ≠ s₂`, `‖s₁‖ ≤ ‖s₂‖`).
3. **`{0, 1, 1/2}` to `{0, 1}` elimination (`exists_elimHalfMatrix`)**: `3 × 3` gadget
   eliminating `{0, 1/2, 1}` columns into `{0, 1}` matrices over three Gaussian elimination steps.
4. **Dyadic approximation matrix (`dyadicBlockMatrix`)**: `(3n^2 + n) × (3n^2 + n)` block matrix
   with entries in `{0, 1/2, 1}` whose `(3n^2)`-th iterate approximates any `[-1, 1]^{n × n}`
   matrix to entrywise accuracy `2 ^ (-3n)`.

## Main declarations

* `Papers.arxiv_2303_04892.PartialCP`, `Papers.arxiv_2303_04892.trailingSubmatrix`,
  `Papers.arxiv_2303_04892.completePivotedSet_of_partialCP`.
* `Papers.arxiv_2303_04892.IsZeroOne`, `Papers.arxiv_2303_04892.IsHalfZeroOne`,
  `Papers.arxiv_2303_04892.exists_padZeroOne`, `Papers.arxiv_2303_04892.liftTwoValues`.
* `Papers.arxiv_2303_04892.exists_elimHalfMatrix`.
* `Papers.arxiv_2303_04892.exists_signed_dyadic_digits`,
  `Papers.arxiv_2303_04892.dyadicBlockMatrix`,
  `Papers.arxiv_2303_04892.dyadicBlockMatrix_partialCP`,
  `Papers.arxiv_2303_04892.dyadicBlockMatrix_submatrix_end`.

## Source correspondence

Corresponds to the constructive matrix reductions in the proof of `\label{thm:restrict}`
(Section `\label{sec:constrain}`, `main.tex`, lines 855–868).

## Formalization Notes

* In `main.tex:864`, the display for $E^{(n+1)}$ writes $\frac{1}{4} I$ across all rows of the
  last block column; `dyadicBlockMatrix_geIter` establishes the exact step-by-step invariant
  $(1 / 2^{t+1}) I$ after $t$ block steps ($t = 1, \dots, 3n$), yielding the exact terminal
  matrix $E^{(3n^2+1)}$ in `main.tex:867`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

section RestrictGadgets

/-! ### Section 1: Multi-Step Partial Complete Pivoting and Trailing Submatrices -/

/-- A matrix `B : Matrix (Fin m) (Fin m) ℝ` is partially completely pivoted through `p` steps if
`p ≤ m` and at every step `k < p`, the `k`-th pivot is nonzero and dominates all entries in the
trailing `(m - k) × (m - k)` submatrix. -/
def PartialCP {m : ℕ} (p : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  p ≤ m ∧ ∀ k : Fin m, k.val < p →
    Matrix.geIter B k.val k k ≠ 0 ∧
      ∀ i j : Fin m, k ≤ i → k ≤ j → ‖Matrix.geIter B k.val i j‖ ≤ ‖Matrix.geIter B k.val k k‖

/-- Trailing `n × n` principal submatrix starting at offset `p` (`p + n = q`). -/
def trailingSubmatrix {q : ℕ} (p n : ℕ) (hp : p + n = q)
    (M : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix (fun i ↦ ⟨p + i.val, by omega⟩) (fun j ↦ ⟨p + j.val, by omega⟩)

@[simp]
theorem trailingSubmatrix_apply {q : ℕ} (p n : ℕ) (hp : p + n = q)
    (M : Matrix (Fin q) (Fin q) ℝ) (i j : Fin n) :
    trailingSubmatrix p n hp M i j = M ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩ := rfl

/-- Zero-step partial complete pivoting holds unconditionally. -/
theorem partialCP_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : PartialCP 0 B :=
  ⟨Nat.zero_le m, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩

private lemma geStep_submatrix_val_equiv {m m' : ℕ} (e : Fin m ≃ Fin m')
    (he : ∀ x : Fin m, (e x).val = x.val) (M : Matrix (Fin m') (Fin m') ℝ) (k : ℕ) :
    Matrix.geStep (M.submatrix e e) k = (Matrix.geStep M k).submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.geStep_apply]
  by_cases hk : k < m
  · have hk' : k < m' := by
      have hlt := (e ⟨k, hk⟩).isLt
      have heq := he ⟨k, hk⟩
      dsimp at heq
      omega
    have hidx : e ⟨k, hk⟩ = ⟨k, hk'⟩ := Fin.ext (he ⟨k, hk⟩)
    simp only [hk, hk', ↓reduceDIte, he, hidx]
  · have hk' : ¬ k < m' := fun h ↦ by
      have h1 : (e.symm ⟨k, h⟩).val < m := (e.symm ⟨k, h⟩).isLt
      rw [← he (e.symm ⟨k, h⟩), e.apply_symm_apply] at h1
      exact hk h1
    simp [hk, hk']

/-- Reindexing by a `.val`-preserving equivalence commutes with `Matrix.geIter`. -/
theorem geIter_submatrix_val_equiv {m m' : ℕ} (e : Fin m ≃ Fin m')
    (he : ∀ x : Fin m, (e x).val = x.val) (M : Matrix (Fin m') (Fin m') ℝ) (k : ℕ) :
    Matrix.geIter (M.submatrix e e) k = (Matrix.geIter M k).submatrix e e := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Matrix.geIter_succ, Matrix.geIter_succ, ih, geStep_submatrix_val_equiv e he]

/-- Reindexing by a `.val`-preserving equivalence preserves `PartialCP`. -/
theorem partialCP_submatrix_val_equiv {m m' p : ℕ} (e : Fin m ≃ Fin m')
    (he : ∀ x : Fin m, (e x).val = x.val) {M : Matrix (Fin m') (Fin m') ℝ}
    (hM : PartialCP p M) : PartialCP p (M.submatrix e e) := by
  have hmm' : m = m' := Fintype.card_fin m ▸ Fintype.card_fin m' ▸ Fintype.card_congr e
  refine ⟨hmm' ▸ hM.1, fun k hk ↦ ?_⟩
  obtain ⟨hpiv, hcp⟩ := hM.2 (e k) (by rw [he]; exact hk)
  refine ⟨?_, fun i j hik hjk ↦ ?_⟩
  · rw [geIter_submatrix_val_equiv e he, Matrix.submatrix_apply, ← he k]
    exact hpiv
  · have hik' : e k ≤ e i := by rw [Fin.le_def, he, he]; exact hik
    have hjk' : e k ≤ e j := by rw [Fin.le_def, he, he]; exact hjk
    rw [geIter_submatrix_val_equiv e he, Matrix.submatrix_apply, Matrix.submatrix_apply, ← he k]
    exact hcp (e i) (e j) hik' hjk'

private lemma partialCP_smul {q p : ℕ} {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : PartialCP p M) : PartialCP p (c • M) := by
  refine ⟨hM.1, fun k hk ↦ ?_⟩
  obtain ⟨hpiv, hcp⟩ := hM.2 k hk
  refine ⟨?_, fun i j hik hjk ↦ ?_⟩
  · rw [Matrix.geIter_smul, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc hpiv
  · rw [Matrix.geIter_smul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hcp i j hik hjk) (norm_nonneg c)

/-- One-step Schur lifting `Matrix.geLift` advances `PartialCP p` to `PartialCP (p + 1)`. -/
theorem partialCP_geLift {q p : ℕ} {d : ℝ} {c r : Fin q → ℝ}
    {M : Matrix (Fin q) (Fin q) ℝ} (hd : d ≠ 0) (hc : ∀ i, ‖c i‖ ≤ ‖d‖)
    (hr : ∀ j, ‖r j‖ ≤ ‖d‖) (hM0 : ∀ i j, ‖M i j + c i * r j / d‖ ≤ ‖d‖)
    (hM : PartialCP p M) : PartialCP (p + 1) (Matrix.geLift d c r M) := by
  refine ⟨Nat.add_le_add_right hM.1 1, fun k hk ↦ ?_⟩
  cases k using Fin.cases with
  | zero =>
      refine ⟨by simpa using hd, fun i j _ _ ↦ ?_⟩
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => exact le_rfl
          | succ j' => exact hr j'
      | succ i' =>
          cases j using Fin.cases with
          | zero => exact hc i'
          | succ j' => exact hM0 i' j'
  | succ k' =>
      have hk' : k'.val < p := Nat.lt_of_succ_lt_succ hk
      obtain ⟨hpiv, hcp⟩ := hM.2 k' hk'
      have hval : k'.succ.val = k'.val + 1 := Fin.val_succ k'
      have hdiag : Matrix.geIter (Matrix.geLift d c r M) (k'.val + 1) k'.succ k'.succ =
          Matrix.geIter M k'.val k' k' := by
        have h := congrFun (congrFun (Matrix.geIter_geLift_succ_submatrix d c r M k'.val) k') k'
        simpa using h
      refine ⟨?_, fun i j hik hjk ↦ ?_⟩
      · rw [hval, hdiag]; exact hpiv
      · cases i using Fin.cases with
        | zero => exact (not_lt_of_ge hik (Fin.succ_pos k')).elim
        | succ i' =>
            cases j using Fin.cases with
            | zero => exact (not_lt_of_ge hjk (Fin.succ_pos k')).elim
            | succ j' =>
                have hij : Matrix.geIter (Matrix.geLift d c r M) (k'.val + 1) i'.succ j'.succ =
                    Matrix.geIter M k'.val i' j' := by
                  have h := congrFun
                    (congrFun (Matrix.geIter_geLift_succ_submatrix d c r M k'.val) i') j'
                  simpa using h
                rw [hval, hij, hdiag]
                exact hcp i' j' (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)

/-- Elimination iterates beyond offset `p` commute with `trailingSubmatrix p n`. -/
theorem geIter_trailingSubmatrix :
    ∀ {q : ℕ} (p n : ℕ) (hp : p + n = q) (B : Matrix (Fin q) (Fin q) ℝ) (r : ℕ),
      trailingSubmatrix p n hp (Matrix.geIter B (p + r)) =
        Matrix.geIter (trailingSubmatrix p n hp (Matrix.geIter B p)) r
  | _, _, _, _, _, 0 => rfl
  | q, p, n, hp, B, r + 1 => by
      rw [← add_assoc, Matrix.geIter_succ, Matrix.geIter_succ,
        ← geIter_trailingSubmatrix p n hp B r]
      ext i j
      simp only [trailingSubmatrix_apply, Matrix.geStep_apply]
      by_cases hr : r < n
      · have hpr : p + r < q := by omega
        have h1 : p + r < p + i.val ∧ p + r < p + j.val ↔ r < i.val ∧ r < j.val := by omega
        simp only [hpr, hr, ↓reduceDIte, h1]
      · have hpr : ¬ p + r < q := by omega
        simp [hpr, hr]

private lemma det_ne_zero_of_partialCP_aux :
    ∀ (p : ℕ) {q n : ℕ} (hp : p + n = q) (B : Matrix (Fin q) (Fin q) ℝ),
      PartialCP p B → (trailingSubmatrix p n hp (Matrix.geIter B p)).det ≠ 0 → B.det ≠ 0
  | 0, q, n, hp, B, _, hM => by
      have hqn : n = q := by omega
      subst hqn
      have hId : trailingSubmatrix 0 n hp (Matrix.geIter B 0) = B := by
        ext i j; simp [trailingSubmatrix]
      rw [hId] at hM
      exact hM
  | p + 1, q, n, hp, B, hB, hM => by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨p + n, by omega⟩
      have hB'0 : B 0 0 ≠ 0 := by
        have h0 := (hB.2 ⟨0, Nat.zero_lt_succ m⟩ (Nat.zero_lt_succ p)).1
        simpa using h0
      have hsc_pcp : PartialCP p (Matrix.schurComplement0 B) := by
        refine ⟨by omega, fun k hk ↦ ?_⟩
        obtain ⟨hpiv, hcp⟩ := hB.2 k.succ (Nat.succ_lt_succ hk)
        refine ⟨?_, fun i j hik hjk ↦ ?_⟩
        · have h := congrFun (congrFun (Matrix.geIter_submatrix_succ B k.val) k) k
          simpa using h.symm ▸ hpiv
        · have hi := congrFun (congrFun (Matrix.geIter_submatrix_succ B k.val) i) j
          have hd := congrFun (congrFun (Matrix.geIter_submatrix_succ B k.val) k) k
          simp only [Matrix.submatrix_apply] at hi hd
          rw [hi, hd]
          exact hcp i.succ j.succ (Fin.succ_le_succ_iff.mpr hik) (Fin.succ_le_succ_iff.mpr hjk)
      have hsc_sub : trailingSubmatrix p n (by omega)
          (Matrix.geIter (Matrix.schurComplement0 B) p) =
            trailingSubmatrix (p + 1) n hp (Matrix.geIter B (p + 1)) := by
        ext i j
        simp only [trailingSubmatrix_apply, Matrix.geIter_submatrix_succ, Matrix.submatrix_apply]
        congr 1 <;> (ext; simp; omega)
      have hsc_det : (Matrix.schurComplement0 B).det ≠ 0 :=
        det_ne_zero_of_partialCP_aux p (by omega) (Matrix.schurComplement0 B) hsc_pcp
          (hsc_sub.symm ▸ hM)
      rw [Matrix.det_eq_mul_det_schurComplement0 hB'0]
      exact mul_ne_zero hB'0 hsc_det

/-- If `B` is partially completely pivoted through `p` steps and its trailing `n × n` iterate at
step `p` lies in `completePivotedSet n Set.univ`, then `B ∈ completePivotedSet q S`. -/
theorem completePivotedSet_of_partialCP {q p n : ℕ} (hp : p + n = q) {S : Set ℝ}
    {B : Matrix (Fin q) (Fin q) ℝ} (hB : PartialCP p B) (hS : ∀ i j, B i j ∈ S)
    (hM : trailingSubmatrix p n hp (Matrix.geIter B p) ∈ Matrix.completePivotedSet n Set.univ) :
    B ∈ Matrix.completePivotedSet q S := by
  refine ⟨det_ne_zero_of_partialCP_aux p hp B hB hM.1, hS, fun k i j hik hjk ↦ ?_⟩
  by_cases hkp : k.val < p
  · exact (hB.2 k hkp).2 i j hik hjk
  · have hpk : p ≤ k.val := Nat.not_lt.mp hkp
    have hpi : p ≤ i.val := le_trans hpk hik
    have hpj : p ≤ j.val := le_trans hpk hjk
    let rk : Fin n := ⟨k.val - p, by omega⟩
    let ri : Fin n := ⟨i.val - p, by omega⟩
    let rj : Fin n := ⟨j.val - p, by omega⟩
    have hk_eq : k = ⟨p + rk.val, by omega⟩ := by ext; simp [rk]; omega
    have hi_eq : i = ⟨p + ri.val, by omega⟩ := by ext; simp [ri]; omega
    have hj_eq : j = ⟨p + rj.val, by omega⟩ := by ext; simp [rj]; omega
    have hkval : k.val = p + rk.val := by simp [rk]; omega
    rw [hkval, hk_eq, hi_eq, hj_eq]
    have hsub := congrFun (congrFun (geIter_trailingSubmatrix p n hp B rk.val) ri) rj
    have hsub_diag := congrFun (congrFun (geIter_trailingSubmatrix p n hp B rk.val) rk) rk
    simp only [trailingSubmatrix_apply] at hsub hsub_diag
    rw [hsub, hsub_diag]
    exact hM.2.2 rk ri rj (by simp [rk, ri]; omega) (by simp [rk, rj]; omega)

/-! ### Section 2: Padding and Two-Value Lifting on `{0, 1}` Matrices -/

/-- Predicate asserting that `x : ℝ` belongs to `{0, 1}`. -/
def IsZeroOne (x : ℝ) : Prop := x = 0 ∨ x = 1

/-- Predicate asserting that `x : ℝ` belongs to `{0, 1 / 2, 1}`. -/
def IsHalfZeroOne (x : ℝ) : Prop := x = 0 ∨ x = 1 / 2 ∨ x = 1

/-- Conversion from `IsZeroOne` to `IsHalfZeroOne`. -/
theorem isZeroOne_to_half {x : ℝ} (hx : IsZeroOne x) : IsHalfZeroOne x := by
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

/-- Norm bound `‖x‖ ≤ 1` for `x ∈ {0, 1}`. -/
theorem isZeroOne_norm_le_one {x : ℝ} (hx : IsZeroOne x) : ‖x‖ ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Norm bound `‖x‖ ≤ 1` for `x ∈ {0, 1 / 2, 1}`. -/
theorem isHalfZeroOne_norm_le_one {x : ℝ} (hx : IsHalfZeroOne x) : ‖x‖ ≤ 1 := by
  rcases hx with rfl | rfl | rfl <;> norm_num

private lemma padZeroOne_step {q p n : ℕ} (hp : p + n = q) {C : Matrix (Fin q) (Fin q) ℝ}
    (hC01 : ∀ i j, IsZeroOne (C i j)) (hCp : PartialCP p C) :
    (∀ i j, IsZeroOne (Matrix.geBlockDiagOne C i j)) ∧
      PartialCP (p + 1) (Matrix.geBlockDiagOne C) ∧
      trailingSubmatrix (p + 1) n (by omega) (Matrix.geIter (Matrix.geBlockDiagOne C) (p + 1)) =
        trailingSubmatrix p n hp (Matrix.geIter C p) := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact Or.inr rfl
        | succ _ => exact Or.inl rfl
    | succ i' =>
        cases j using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j' => simpa [Matrix.geBlockDiagOne_def] using hC01 i' j'
  · rw [Matrix.geBlockDiagOne_def]
    refine partialCP_geLift one_ne_zero (fun _ ↦ by simp) (fun _ ↦ by simp) (fun i j ↦ ?_) hCp
    simpa using isZeroOne_norm_le_one (hC01 i j)
  · ext i j
    simp only [trailingSubmatrix_apply, Matrix.geBlockDiagOne_def]
    have hi : (⟨(p + 1) + i.val, by omega⟩ : Fin (q + 1)) =
        (⟨p + i.val, by omega⟩ : Fin q).succ := by ext; simp; omega
    have hj : (⟨(p + 1) + j.val, by omega⟩ : Fin (q + 1)) =
        (⟨p + j.val, by omega⟩ : Fin q).succ := by ext; simp; omega
    rw [hi, hj]
    have h := congrFun (congrFun (Matrix.geIter_geLift_succ_submatrix 1 0 0 C p)
      ⟨p + i.val, by omega⟩) ⟨p + j.val, by omega⟩
    simpa using h

/-- Padding a `{0, 1}` matrix `C` by `d` unit diagonal steps preserves `{0, 1}` entries, advances
`PartialCP p` to `PartialCP (p + d)`, and preserves the trailing `n × n` iterate. -/
theorem exists_padZeroOne :
    ∀ (d : ℕ) {q p n : ℕ} (hp : p + n = q) (C : Matrix (Fin q) (Fin q) ℝ),
      (∀ i j, IsZeroOne (C i j)) →
      PartialCP p C →
      ∃ C' : Matrix (Fin (q + d)) (Fin (q + d)) ℝ,
        (∀ i j, IsZeroOne (C' i j)) ∧
          PartialCP (p + d) C' ∧
          trailingSubmatrix (p + d) n (by omega) (Matrix.geIter C' (p + d)) =
            trailingSubmatrix p n hp (Matrix.geIter C p)
  | 0, _, _, _, _, C, hC01, hCp => ⟨C, hC01, hCp, rfl⟩
  | d + 1, _, _, n, hp, C, hC01, hCp => by
      obtain ⟨C', hC'01, hC'p, hC'sub⟩ := exists_padZeroOne d hp C hC01 hCp
      obtain ⟨h1, h2, h3⟩ := padZeroOne_step (n := n) (by omega) hC'01 hC'p
      exact ⟨Matrix.geBlockDiagOne C', h1, h2, h3.trans hC'sub⟩

/-- Two-value lift from `{0, 1}` to `{s₁, s₂}` (`s₁ ≠ s₂`, `‖s₁‖ ≤ ‖s₂‖`) via
`Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • C)`. -/
theorem liftTwoValues {q p n : ℕ} (hp : p + n = q) {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (habs : ‖s₁‖ ≤ ‖s₂‖) {C : Matrix (Fin q) (Fin q) ℝ} (hC01 : ∀ i j, IsZeroOne (C i j))
    (hCp : PartialCP p C) :
    let B := Matrix.geLift s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • C)
    (∀ i j, B i j = s₁ ∨ B i j = s₂) ∧
      Matrix.geMaxNorm B = ‖s₂‖ ∧
      PartialCP (p + 1) B ∧
      trailingSubmatrix (p + 1) n (by omega) (Matrix.geIter B (p + 1)) =
        (s₁ - s₂) • trailingSubmatrix p n hp (Matrix.geIter C p) := by
  intro B
  have hs₂ : s₂ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at habs
    exact hne ((norm_le_zero_iff.mp habs).trans h0.symm)
  have hB_vals : ∀ i j, B i j = s₁ ∨ B i j = s₂ := by
    intro i j
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact Or.inr rfl
        | succ _ => exact Or.inr rfl
    | succ i' =>
        cases j using Fin.cases with
        | zero => exact Or.inr rfl
        | succ j' =>
            rcases hC01 i' j' with h0 | h1
            · exact Or.inr (by simp [B, h0, hs₂])
            · exact Or.inl (by simp [B, h1, hs₂])
  have hB_norm : Matrix.geMaxNorm B = ‖s₂‖ := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.geMaxNorm_le_iff (norm_nonneg s₂)]
      intro i j
      rcases hB_vals i j with h1 | h2
      · simpa [h1] using habs
      · simp [h2]
    · simpa [B] using Matrix.norm_apply_le_geMaxNorm B 0 0
  have hB_pcp : PartialCP (p + 1) B := by
    refine partialCP_geLift hs₂ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun i j ↦ ?_)
      (partialCP_smul (sub_ne_zero.mpr hne) hCp)
    have hval : ((s₁ - s₂) • C) i j + s₂ * s₂ / s₂ = B i.succ j.succ := by simp [B]
    rw [hval]
    rcases hB_vals i.succ j.succ with h1 | h2
    · simpa [h1] using habs
    · simp [h2]
  have hB_sub :
      trailingSubmatrix (p + 1) n (by omega) (Matrix.geIter B (p + 1)) =
        (s₁ - s₂) • trailingSubmatrix p n hp (Matrix.geIter C p) := by
    ext i j
    simp only [trailingSubmatrix_apply, Matrix.smul_apply, smul_eq_mul, B]
    have hi : (⟨(p + 1) + i.val, by omega⟩ : Fin (q + 1)) =
        (⟨p + i.val, by omega⟩ : Fin q).succ := by ext; simp; omega
    have hj : (⟨(p + 1) + j.val, by omega⟩ : Fin (q + 1)) =
        (⟨p + j.val, by omega⟩ : Fin q).succ := by ext; simp; omega
    rw [hi, hj]
    have h := congrFun (congrFun
      (Matrix.geIter_geLift_succ_submatrix s₂ (fun _ ↦ s₂) (fun _ ↦ s₂) ((s₁ - s₂) • C) p)
      ⟨p + i.val, by omega⟩) ⟨p + j.val, by omega⟩
    simp only [Matrix.submatrix_apply, Matrix.geIter_smul, Matrix.smul_apply, smul_eq_mul] at h
    exact h
  exact ⟨hB_vals, hB_norm, hB_pcp, hB_sub⟩

/-! ### Section 3: `{0, 1, 1/2}` to `{0, 1}` Gadget Elimination -/

private noncomputable def gadgetCore (a b : ℕ) : ℝ :=
  if (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) then 1 else 0

private noncomputable def gadgetMatrix {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (j₀ : Fin q) :
    Matrix (Fin (3 + q)) (Fin (3 + q)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then
        gadgetCore i.val j.val
      else
        if i.val = 2 ∧ j.val - 3 = j₀.val then 1 else 0
    else
      if hj : j.val < 3 then
        if j.val = 2 then
          if M ⟨i.val - 3, by omega⟩ j₀ = 1 / 2 then 1 else 0
        else 0
      else
        if j.val - 3 = j₀.val then
          if M ⟨i.val - 3, by omega⟩ j₀ = 0 then 0 else 1
        else
          M ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

private lemma gadgetMatrix_step1 {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (j₀ : Fin q)
    {i j : Fin (3 + q)} (hi : 1 ≤ i.val) (hj : 1 ≤ j.val) :
    Matrix.geIter (gadgetMatrix M j₀) 1 i j =
      if i.val < 3 then
        if j.val < 3 then
          if i.val = 1 ∧ j.val = 1 then -1 else 1
        else gadgetMatrix M j₀ i j
      else gadgetMatrix M j₀ i j := by
  rw [Matrix.geIter_succ, Matrix.geIter_zero, Matrix.geStep_apply]
  have h0 : 0 < 3 + q := by omega
  have hlt : 0 < i.val ∧ 0 < j.val := ⟨by omega, by omega⟩
  simp only [h0, hlt, and_self, ↓reduceDIte]
  have hpiv : gadgetMatrix M j₀ ⟨0, h0⟩ ⟨0, h0⟩ = 1 := by
    rw [gadgetMatrix, Matrix.of_apply]; simp [gadgetCore]
  rw [hpiv, div_one]
  by_cases hi3 : i.val < 3
  · by_cases hj3 : j.val < 3
    · simp only [hi3, hj3, ↓reduceIte]
      interval_cases hi_v : i.val <;> interval_cases hj_v : j.val
      · simp only [gadgetMatrix, Matrix.of_apply, hi3, (by decide : 0 < 3), ↓reduceDIte,
          gadgetCore, hi_v, hj_v]; norm_num
      · simp only [gadgetMatrix, Matrix.of_apply, hi3, (by decide : 0 < 3), ↓reduceDIte,
          gadgetCore, hi_v, hj_v]; norm_num
      · simp only [gadgetMatrix, Matrix.of_apply, hi3, (by decide : 0 < 3), ↓reduceDIte,
          gadgetCore, hi_v, hj_v]; norm_num
      · simp only [gadgetMatrix, Matrix.of_apply, hi3, (by decide : 0 < 3), ↓reduceDIte,
          gadgetCore, hi_v, hj_v]; norm_num
    · have h0j : gadgetMatrix M j₀ ⟨0, h0⟩ j = 0 := by
        rw [gadgetMatrix, Matrix.of_apply]
        simp only [(by decide : 0 < 3), hj3, ↓reduceDIte]; norm_num
      simp only [hi3, hj3, ↓reduceIte, h0j, mul_zero, sub_zero]
  · have hi0 : gadgetMatrix M j₀ i ⟨0, h0⟩ = 0 := by
      rw [gadgetMatrix, Matrix.of_apply]
      simp only [hi3, (by decide : 0 < 3), ↓reduceDIte]; norm_num
    simp only [hi3, ↓reduceIte, hi0, zero_mul, sub_zero]

private lemma gadgetMatrix_step2 {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (j₀ : Fin q)
    {i j : Fin (3 + q)} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    Matrix.geIter (gadgetMatrix M j₀) 2 i j =
      if i.val = 2 ∧ j.val = 2 then 2 else gadgetMatrix M j₀ i j := by
  rw [Matrix.geIter_succ, Matrix.geStep_apply]
  have h1 : 1 < 3 + q := by omega
  have hlt : 1 < i.val ∧ 1 < j.val := ⟨by omega, by omega⟩
  simp only [h1, hlt, and_self, ↓reduceDIte]
  have hpiv : Matrix.geIter (gadgetMatrix M j₀) 1 ⟨1, h1⟩ ⟨1, h1⟩ = -1 := by
    rw [gadgetMatrix_step1 M j₀ le_rfl le_rfl]; simp
  rw [hpiv]
  by_cases hi3 : i.val < 3
  · have hi2 : i.val = 2 := by omega
    by_cases hj3 : j.val < 3
    · have hj2 : j.val = 2 := by omega
      have h21 : Matrix.geIter (gadgetMatrix M j₀) 1 i ⟨1, h1⟩ = 1 := by
        rw [gadgetMatrix_step1 M j₀ (by omega) le_rfl]
        simp only [(by decide : 1 < 3), ↓reduceIte, hi2]; norm_num
      have h12 : Matrix.geIter (gadgetMatrix M j₀) 1 ⟨1, h1⟩ j = 1 := by
        rw [gadgetMatrix_step1 M j₀ le_rfl (by omega)]
        simp only [(by decide : 1 < 3), ↓reduceIte, hj2]; norm_num
      have h22 : Matrix.geIter (gadgetMatrix M j₀) 1 i j = 1 := by
        rw [gadgetMatrix_step1 M j₀ (by omega) (by omega)]
        simp only [hj3, ↓reduceIte, hi2]; norm_num
      rw [h22, h21, h12]
      simp only [hi2, hj2, and_self, ↓reduceIte]
      norm_num
    · have h1j : Matrix.geIter (gadgetMatrix M j₀) 1 ⟨1, h1⟩ j = 0 := by
        rw [gadgetMatrix_step1 M j₀ le_rfl (by omega), gadgetMatrix, Matrix.of_apply]
        simp only [(by decide : 1 < 3), hj3, ↓reduceIte, ↓reduceDIte]; norm_num
      have hij : Matrix.geIter (gadgetMatrix M j₀) 1 i j = gadgetMatrix M j₀ i j := by
        rw [gadgetMatrix_step1 M j₀ (by omega) (by omega)]
        simp only [hi3, hj3, ↓reduceIte]
      rw [hij, h1j]
      simp only [show ¬(i.val = 2 ∧ j.val = 2) by omega, ↓reduceIte, mul_zero, zero_div, sub_zero]
  · have hi1 : Matrix.geIter (gadgetMatrix M j₀) 1 i ⟨1, h1⟩ = 0 := by
      rw [gadgetMatrix_step1 M j₀ (by omega) le_rfl, gadgetMatrix, Matrix.of_apply]
      simp only [hi3, (by decide : 1 < 3), ↓reduceIte, ↓reduceDIte]; norm_num
    have hij : Matrix.geIter (gadgetMatrix M j₀) 1 i j = gadgetMatrix M j₀ i j := by
      rw [gadgetMatrix_step1 M j₀ (by omega) (by omega)]
      simp only [hi3, ↓reduceIte]
    rw [hij, hi1]
    simp only [show ¬(i.val = 2 ∧ j.val = 2) by omega, ↓reduceIte, zero_mul, zero_div, sub_zero]

private lemma gadgetMatrix_step3_submatrix {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : ∀ i j, IsHalfZeroOne (M i j)) (j₀ : Fin q) :
    trailingSubmatrix 3 q rfl (Matrix.geIter (gadgetMatrix M j₀) 3) = M := by
  ext i' j'
  rw [trailingSubmatrix_apply, Matrix.geIter_succ, Matrix.geStep_apply]
  have h2 : 2 < 3 + q := by omega
  have hlt : 2 < 3 + i'.val ∧ 2 < 3 + j'.val := by omega
  simp only [h2, hlt, and_self, ↓reduceDIte]
  have hpiv : Matrix.geIter (gadgetMatrix M j₀) 2 ⟨2, h2⟩ ⟨2, h2⟩ = 2 := by
    rw [gadgetMatrix_step2 M j₀ le_rfl le_rfl]; simp
  have hij : Matrix.geIter (gadgetMatrix M j₀) 2 ⟨3 + i'.val, by omega⟩ ⟨3 + j'.val, by omega⟩ =
      gadgetMatrix M j₀ ⟨3 + i'.val, by omega⟩ ⟨3 + j'.val, by omega⟩ := by
    rw [gadgetMatrix_step2 M j₀ (by dsimp; omega) (by dsimp; omega)]
    exact ite_eq_right_iff.mpr (by dsimp; omega)
  have hi2 : Matrix.geIter (gadgetMatrix M j₀) 2 ⟨3 + i'.val, by omega⟩ ⟨2, h2⟩ =
      gadgetMatrix M j₀ ⟨3 + i'.val, by omega⟩ ⟨2, h2⟩ := by
    rw [gadgetMatrix_step2 M j₀ (by dsimp; omega) le_rfl]
    exact ite_eq_right_iff.mpr (by dsimp; omega)
  have h2j : Matrix.geIter (gadgetMatrix M j₀) 2 ⟨2, h2⟩ ⟨3 + j'.val, by omega⟩ =
      gadgetMatrix M j₀ ⟨2, h2⟩ ⟨3 + j'.val, by omega⟩ := by
    rw [gadgetMatrix_step2 M j₀ le_rfl (by dsimp; omega)]
    exact ite_eq_right_iff.mpr (by dsimp; omega)
  rw [hij, hi2, h2j, hpiv]
  have hnot3i : ¬ 3 + i'.val < 3 := by omega
  have hnot3j : ¬ 3 + j'.val < 3 := by omega
  simp only [gadgetMatrix, Matrix.of_apply, hnot3i, hnot3j, ↓reduceDIte,
    Nat.add_sub_cancel_left, (by decide : 2 < 3)]
  simp only [↓reduceIte, true_and]
  by_cases hj : j'.val = j₀.val
  · have hj_eq : j' = j₀ := Fin.ext hj
    subst hj_eq
    simp only [↓reduceIte, mul_one]
    rcases hM i' j' with h0 | hhalf | h1
    · simp [h0]
    · rw [hhalf]; norm_num
    · rw [h1]; norm_num
  · simp [hj]

private lemma gadgetMatrix_partialCP {q p : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : ∀ i j, IsHalfZeroOne (M i j)) (hMp : PartialCP p M) (j₀ : Fin q) :
    PartialCP (3 + p) (gadgetMatrix M j₀) := by
  have hC_half : ∀ i j, IsHalfZeroOne (gadgetMatrix M j₀ i j) := by
    intro i j
    rw [gadgetMatrix, Matrix.of_apply]
    split_ifs with hi hj h1 hj2 h2 h3 h4
    · simp only [gadgetCore]; split_ifs <;> [exact Or.inr (Or.inr rfl); exact Or.inl rfl]
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact hM _ _
  refine ⟨Nat.add_le_add_left hMp.1 3, fun k hk ↦ ?_⟩
  by_cases hk3 : k.val < 3
  · interval_cases hk_val : k.val
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk_val
      rw [hk0]
      refine ⟨by rw [Matrix.geIter_zero, gadgetMatrix, Matrix.of_apply]; simp [gadgetCore],
        fun i j _ _ ↦ ?_⟩
      rw [Matrix.geIter_zero]
      simpa [gadgetMatrix, gadgetCore] using isHalfZeroOne_norm_le_one (hC_half i j)
    · have hk1 : k = ⟨1, by omega⟩ := Fin.ext hk_val
      rw [hk1]
      have hpiv : Matrix.geIter (gadgetMatrix M j₀) 1 ⟨1, by omega⟩ ⟨1, by omega⟩ = -1 := by
        rw [gadgetMatrix_step1 M j₀ le_rfl le_rfl]; simp
      refine ⟨by rw [hpiv]; norm_num, fun i j hik hjk ↦ ?_⟩
      rw [hpiv, norm_neg, norm_one, gadgetMatrix_step1 M j₀ hik hjk]
      by_cases hi3 : i.val < 3
      · by_cases hj3 : j.val < 3
        · simp only [hi3, hj3, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hi3, hj3, ↓reduceIte]
          exact isHalfZeroOne_norm_le_one (hC_half i j)
      · simp only [hi3, ↓reduceIte]
        exact isHalfZeroOne_norm_le_one (hC_half i j)
    · have hk2 : k = ⟨2, by omega⟩ := Fin.ext hk_val
      rw [hk2]
      have hpiv : Matrix.geIter (gadgetMatrix M j₀) 2 ⟨2, by omega⟩ ⟨2, by omega⟩ = 2 := by
        rw [gadgetMatrix_step2 M j₀ le_rfl le_rfl]; simp
      refine ⟨by rw [hpiv]; norm_num, fun i j hik hjk ↦ ?_⟩
      rw [hpiv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        gadgetMatrix_step2 M j₀ hik hjk]
      split_ifs
      · norm_num
      · exact le_trans (isHalfZeroOne_norm_le_one (hC_half i j)) (by norm_num)
  · have h3k : 3 ≤ k.val := Nat.not_lt.mp hk3
    let rk : Fin q := ⟨k.val - 3, by omega⟩
    have hk_eq : k = ⟨3 + rk.val, by omega⟩ := by ext; simp [rk]; omega
    have hkval : k.val = 3 + rk.val := by simp [rk]; omega
    obtain ⟨hpiv, hcp⟩ := hMp.2 rk (by omega)
    have hdiag : Matrix.geIter (gadgetMatrix M j₀) (3 + rk.val)
        ⟨3 + rk.val, by omega⟩ ⟨3 + rk.val, by omega⟩ = Matrix.geIter M rk.val rk rk := by
      have h := congrFun
        (congrFun (geIter_trailingSubmatrix 3 q rfl (gadgetMatrix M j₀) rk.val) rk) rk
      simp only [trailingSubmatrix_apply, gadgetMatrix_step3_submatrix hM j₀] at h
      exact h
    have hpiv_rw : Matrix.geIter (gadgetMatrix M j₀) k.val k k = Matrix.geIter M rk.val rk rk := by
      have h1 : Matrix.geIter (gadgetMatrix M j₀) k.val k k =
          Matrix.geIter (gadgetMatrix M j₀) (3 + rk.val)
            ⟨3 + rk.val, by omega⟩ ⟨3 + rk.val, by omega⟩ := by
        congr 1
      exact h1.trans hdiag
    refine ⟨by rw [hpiv_rw]; exact hpiv, fun i j hik hjk ↦ ?_⟩
    have h3i : 3 ≤ i.val := le_trans h3k hik
    have h3j : 3 ≤ j.val := le_trans h3k hjk
    let ri : Fin q := ⟨i.val - 3, by omega⟩
    let rj : Fin q := ⟨j.val - 3, by omega⟩
    have hij_rw : Matrix.geIter (gadgetMatrix M j₀) k.val i j =
        Matrix.geIter (gadgetMatrix M j₀) (3 + rk.val)
          ⟨3 + ri.val, by omega⟩ ⟨3 + rj.val, by omega⟩ := by
      congr 1
      · ext; simp [ri]; omega
      · ext; simp [rj]; omega
    rw [hij_rw, hpiv_rw]
    have hij := congrFun
      (congrFun (geIter_trailingSubmatrix 3 q rfl (gadgetMatrix M j₀) rk.val) ri) rj
    simp only [trailingSubmatrix_apply, gadgetMatrix_step3_submatrix hM j₀] at hij
    rw [hij]
    exact hcp ri rj (by simp [rk, ri]; omega) (by simp [rk, rj]; omega)

/-- Eliminating `s` columns of `{0, 1/2, 1}` entries into a `{0, 1}` matrix of size `q + 3 * s`
via `3 * s` completely pivoted steps while preserving the trailing `n × n` iterate. -/
theorem exists_elimHalfMatrix :
    ∀ (s : ℕ) {q p n : ℕ} (hp : p + n = q) (M : Matrix (Fin q) (Fin q) ℝ),
      (∀ i j, IsHalfZeroOne (M i j)) →
      (∃ S_cols : Finset (Fin q), S_cols.card ≤ s ∧ ∀ i j, j ∉ S_cols → IsZeroOne (M i j)) →
      PartialCP p M →
      ∃ C : Matrix (Fin (q + 3 * s)) (Fin (q + 3 * s)) ℝ,
        (∀ i j, IsZeroOne (C i j)) ∧
          PartialCP (p + 3 * s) C ∧
          trailingSubmatrix (p + 3 * s) n (by omega) (Matrix.geIter C (p + 3 * s)) =
            trailingSubmatrix p n hp (Matrix.geIter M p)
  | 0, q, p, n, hp, M, _, ⟨S_cols, hcard, h01⟩, hMp => by
      have hemp : S_cols = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨M, fun i j ↦ h01 i j (by simp [hemp]), by simpa using hMp, by simp⟩
  | s + 1, q, p, n, hp, M, hM, ⟨S_cols, hcard, h01⟩, hMp => by
      by_cases hne : S_cols.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hne
        let C₃ : Matrix (Fin (3 + q)) (Fin (3 + q)) ℝ := gadgetMatrix M j₀
        let e : Fin (q + 3) ≃ Fin (3 + q) := finCongr (Nat.add_comm q 3)
        have he : ∀ x : Fin (q + 3), (e x).val = x.val := fun _ ↦ rfl
        let C₁ : Matrix (Fin (q + 3)) (Fin (q + 3)) ℝ := C₃.submatrix e e
        have hC₁_half : ∀ i j, IsHalfZeroOne (C₁ i j) := by
          intro i j
          simp only [C₁, C₃, Matrix.submatrix_apply]
          rw [gadgetMatrix, Matrix.of_apply]
          split_ifs
          · simp only [gadgetCore]; split_ifs <;> [exact Or.inr (Or.inr rfl); exact Or.inl rfl]
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact hM _ _
        let S' : Finset (Fin (q + 3)) :=
          (S_cols.erase j₀).map ⟨fun j ↦ ⟨3 + j.val, by omega⟩, fun a b h ↦ by
            ext; have := congrArg Fin.val h; dsimp at this; omega⟩
        have hS'_card : S'.card ≤ s := by
          rw [Finset.card_map, Finset.card_erase_of_mem hj₀]; omega
        have hC₁_01 : ∀ i j, j ∉ S' → IsZeroOne (C₁ i j) := by
          intro i j hj_not
          simp only [C₁, C₃, Matrix.submatrix_apply]
          rw [gadgetMatrix, Matrix.of_apply]
          split_ifs with hi3 hj3 h1 hj2 h2 h3 h4
          · simp only [gadgetCore]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rw [he j] at hj2 h4
            let j' : Fin q := ⟨j.val - 3, by omega⟩
            have hj'_not : j' ∉ S_cols := by
              intro hj'_mem
              apply hj_not
              rw [Finset.mem_map]
              refine ⟨j', Finset.mem_erase.mpr ⟨fun h_eq ↦ h4 (congrArg Fin.val h_eq), hj'_mem⟩, ?_⟩
              apply Fin.ext
              change 3 + (j.val - 3) = j.val
              omega
            exact h01 _ j' hj'_not
        have hC₁_pcp : PartialCP (p + 3) C₁ := by
          rw [Nat.add_comm p 3]
          exact partialCP_submatrix_val_equiv e he (gadgetMatrix_partialCP hM hMp j₀)
        have hC₁_sub :
            trailingSubmatrix (p + 3) n (by omega) (Matrix.geIter C₁ (p + 3)) =
              trailingSubmatrix p n hp (Matrix.geIter M p) := by
          have hp3 : p + 3 = 3 + p := Nat.add_comm p 3
          ext i j
          simp only [C₁, trailingSubmatrix_apply, geIter_submatrix_val_equiv e he,
            Matrix.submatrix_apply]
          have hi : e ⟨(p + 3) + i.val, by omega⟩ = ⟨3 + (p + i.val), by omega⟩ := by
            ext; dsimp [e]; omega
          have hj : e ⟨(p + 3) + j.val, by omega⟩ = ⟨3 + (p + j.val), by omega⟩ := by
            ext; dsimp [e]; omega
          have hp3' : Matrix.geIter C₃ (p + 3) = Matrix.geIter C₃ (3 + p) := by rw [hp3]
          rw [hp3', hi, hj]
          have h := congrFun (congrFun (geIter_trailingSubmatrix 3 q rfl C₃ p)
            ⟨p + i.val, by omega⟩) ⟨p + j.val, by omega⟩
          simp only [trailingSubmatrix_apply, C₃, gadgetMatrix_step3_submatrix hM j₀] at h
          exact h
        obtain ⟨C, hC01, hCp, hCsub⟩ :=
          exists_elimHalfMatrix s (p := p + 3) (n := n) (by omega) C₁ hC₁_half
            ⟨S', hS'_card, hC₁_01⟩ hC₁_pcp
        let e_fin : Fin (q + 3 * (s + 1)) ≃ Fin ((q + 3) + 3 * s) := finCongr (by omega)
        have he_fin : ∀ x : Fin (q + 3 * (s + 1)), (e_fin x).val = x.val := fun _ ↦ rfl
        refine ⟨C.submatrix e_fin e_fin, fun i j ↦ hC01 _ _, ?_, ?_⟩
        · have hp_eq : p + 3 * (s + 1) = (p + 3) + 3 * s := by omega
          rw [hp_eq]
          exact partialCP_submatrix_val_equiv e_fin he_fin hCp
        · have hp_eq : p + 3 * (s + 1) = (p + 3) + 3 * s := by omega
          ext i j
          simp only [trailingSubmatrix_apply, geIter_submatrix_val_equiv e_fin he_fin,
            Matrix.submatrix_apply]
          have hi : e_fin ⟨(p + 3 * (s + 1)) + i.val, by omega⟩ =
              ⟨((p + 3) + 3 * s) + i.val, by omega⟩ := by ext; dsimp [e_fin]; omega
          have hj : e_fin ⟨(p + 3 * (s + 1)) + j.val, by omega⟩ =
              ⟨((p + 3) + 3 * s) + j.val, by omega⟩ := by ext; dsimp [e_fin]; omega
          have hp_iter : Matrix.geIter C (p + 3 * (s + 1)) = Matrix.geIter C ((p + 3) + 3 * s) := by
            rw [hp_eq]
          rw [hp_iter, hi, hj]
          exact (congrFun (congrFun hCsub i) j).trans (congrFun (congrFun hC₁_sub i) j)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨C, hC01, hCp, hCsub⟩ := exists_padZeroOne (3 * (s + 1)) (n := n) hp M
          (fun i j ↦ h01 i j (by simp [hne])) hMp
        exact ⟨C, hC01, hCp, hCsub⟩

/-! ### Section 4: Dyadic Approximation Matrix `E` -/

private lemma exists_unit_dyadic_digits :
    ∀ (L : ℕ) {y : ℝ}, 0 ≤ y → y ≤ 1 →
      ∃ b : Fin L → ℝ, (∀ s : Fin L, IsZeroOne (b s)) ∧
        |y - ∑ s : Fin L, b s * (1 / 2 : ℝ) ^ (s.val + 1)| ≤ (1 / 2 : ℝ) ^ L
  | 0, y, hy0, hy1 => ⟨fun _ ↦ 0, fun s ↦ Fin.elim0 s, by simp [abs_of_nonneg hy0, hy1]⟩
  | L + 1, y, hy0, hy1 => by
      by_cases hy : y ≤ 1 / 2
      · obtain ⟨b', hb'01, hb'err⟩ := exists_unit_dyadic_digits L (by linarith : 0 ≤ 2 * y)
          (by linarith : 2 * y ≤ 1)
        refine ⟨Fin.cons 0 b', fun s ↦ ?_, ?_⟩
        · cases s using Fin.cases with
          | zero => exact Or.inl rfl
          | succ s' => exact hb'01 s'
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
          have hsum : ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1 + 1) =
              (1 / 2 : ℝ) * ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [pow_succ']
            ring
          rw [hsum]
          have heq : y - (1 / 2 : ℝ) * ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1) =
              (1 / 2 : ℝ) * (2 * y - ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1)) := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
          exact mul_le_mul_of_nonneg_left hb'err (by norm_num)
      · obtain ⟨b', hb'01, hb'err⟩ := exists_unit_dyadic_digits L
          (by linarith : 0 ≤ 2 * y - 1) (by linarith : 2 * y - 1 ≤ 1)
        refine ⟨Fin.cons 1 b', fun s ↦ ?_, ?_⟩
        · cases s using Fin.cases with
          | zero => exact Or.inr rfl
          | succ s' => exact hb'01 s'
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, one_mul, Fin.val_zero, zero_add, pow_one,
            Fin.cons_succ, Fin.val_succ]
          have hsum : ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1 + 1) =
              (1 / 2 : ℝ) * ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [pow_succ']
            ring
          rw [hsum]
          have heq : y - (1 / 2 + (1 / 2 : ℝ) * ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1)) =
              (1 / 2 : ℝ) * ((2 * y - 1) - ∑ x : Fin L, b' x * (1 / 2 : ℝ) ^ (x.val + 1)) := by
            ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
          exact mul_le_mul_of_nonneg_left hb'err (by norm_num)

/-- Signed binary expansion of `x ∈ [-1, 1]` to accuracy `(1 / 2) ^ L`. -/
theorem exists_signed_dyadic_digits (L : ℕ) {x : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1) :
    ∃ r : Fin (L + 1) → ℝ, (∀ s : Fin (L + 1), IsZeroOne (r s)) ∧
      |x - (r 0 - ∑ s : Fin L, r s.succ * (1 / 2 : ℝ) ^ (s.val + 1))| ≤ (1 / 2 : ℝ) ^ L := by
  by_cases hx : 0 ≤ x
  · obtain ⟨b, hb01, hberr⟩ := exists_unit_dyadic_digits L (by linarith : 0 ≤ 1 - x)
      (by linarith : 1 - x ≤ 1)
    let r : Fin (L + 1) → ℝ := Fin.cons 1 b
    refine ⟨r, fun s ↦ ?_, ?_⟩
    · cases s using Fin.cases with
      | zero => exact Or.inr rfl
      | succ s' => exact hb01 s'
    · have hr0 : r 0 = 1 := rfl
      have hrs : ∀ s : Fin L, r s.succ = b s := fun _ ↦ rfl
      simp only [hr0, hrs]
      have heq : x - (1 - ∑ s : Fin L, b s * (1 / 2 : ℝ) ^ (s.val + 1)) =
          -((1 - x) - ∑ s : Fin L, b s * (1 / 2 : ℝ) ^ (s.val + 1)) := by ring
      rw [heq, abs_neg]
      exact hberr
  · obtain ⟨b, hb01, hberr⟩ := exists_unit_dyadic_digits L (by linarith : 0 ≤ -x)
      (by linarith : -x ≤ 1)
    let r : Fin (L + 1) → ℝ := Fin.cons 0 b
    refine ⟨r, fun s ↦ ?_, ?_⟩
    · cases s using Fin.cases with
      | zero => exact Or.inl rfl
      | succ s' => exact hb01 s'
    · have hr0 : r 0 = 0 := rfl
      have hrs : ∀ s : Fin L, r s.succ = b s := fun _ ↦ rfl
      simp only [hr0, hrs]
      have heq : x - (0 - ∑ s : Fin L, b s * (1 / 2 : ℝ) ^ (s.val + 1)) =
          -((-x) - ∑ s : Fin L, b s * (1 / 2 : ℝ) ^ (s.val + 1)) := by ring
      rw [heq, abs_neg]
      exact hberr

/-- `(3n^2 + n) × (3n^2 + n)` block matrix with entries in `{0, 1/2, 1}` constructed from binary
digit matrices `R : Fin (3 * n + 1) → Fin n → Fin n → ℝ`. -/
noncomputable def dyadicBlockMatrix (n : ℕ) (R : Fin (3 * n + 1) → Fin n → Fin n → ℝ) :
    Matrix (Fin (3 * n * n + n)) (Fin (3 * n * n + n)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 * n * n then
      if hj : j.val < 3 * n * n then
        if i.val % n = j.val % n then
          if i.val / n = j.val / n then 1
          else if j.val / n < i.val / n then 1 / 2
          else 0
        else 0
      else
        if i.val % n = j.val - 3 * n * n then 1 / 2 else 0
    else
      if hj : j.val < 3 * n * n then
        R ⟨j.val / n + 1, by
          have hmul : j.val < n * (3 * n) := by
            linarith [hj, show 3 * n * n = n * (3 * n) by ring]
          have : j.val / n < 3 * n := Nat.div_lt_of_lt_mul hmul
          omega⟩ ⟨i.val - 3 * n * n, by omega⟩ ⟨j.val % n, Nat.mod_lt _ (by omega)⟩
      else
        R 0 ⟨i.val - 3 * n * n, by omega⟩ ⟨j.val - 3 * n * n, by omega⟩

/-- Every entry of `dyadicBlockMatrix n R` belongs to `{0, 1/2, 1}` when `R` is `{0, 1}`-valued. -/
theorem dyadicBlockMatrix_halfZeroOne {n : ℕ}
    {R : Fin (3 * n + 1) → Fin n → Fin n → ℝ}
    (hR : ∀ b i j, IsZeroOne (R b i j)) (i j : Fin (3 * n * n + n)) :
    IsHalfZeroOne (dyadicBlockMatrix n R i j) := by
  rw [dyadicBlockMatrix, Matrix.of_apply]
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact isZeroOne_to_half (hR _ _ _)
  · exact isZeroOne_to_half (hR _ _ _)

private lemma div_mod_succ_eq {k n : ℕ} (hn : 0 < n) :
    (k % n + 1 = n ∧ (k + 1) / n = k / n + 1 ∧ (k + 1) % n = 0) ∨
      (k % n + 1 < n ∧ (k + 1) / n = k / n ∧ (k + 1) % n = k % n + 1) := by
  have hmod_lt : k % n < n := Nat.mod_lt k hn
  have hdm := Nat.div_add_mod k n
  by_cases hwrap : k % n + 1 = n
  · refine Or.inl ⟨hwrap, ?_, ?_⟩
    · have hk1 : k + 1 = (k / n + 1) * n := by linarith
      rw [hk1, Nat.mul_div_cancel _ hn]
    · have hk1 : k + 1 = (k / n + 1) * n := by linarith
      rw [hk1, Nat.mul_mod_left]
  · refine Or.inr ⟨by omega, ?_, ?_⟩
    · have hk1 : k + 1 = (k % n + 1) + n * (k / n) := by linarith
      rw [hk1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), zero_add]
    · have hk1 : k + 1 = (k % n + 1) + n * (k / n) := by linarith
      rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private def blockSteps (n k jv : ℕ) : ℕ :=
  if jv - 3 * n * n < k % n then k / n + 1 else k / n

private lemma blockSteps_zero (n jv : ℕ) : blockSteps n 0 jv = 0 := by
  simp [blockSteps]

private lemma blockSteps_end {n : ℕ} (hn : 0 < n) (jv : ℕ) :
    blockSteps n (3 * n * n) jv = 3 * n := by
  have hmul : 3 * n * n = (3 * n) * n := by ring
  rw [blockSteps, hmul, Nat.mul_mod_left, Nat.mul_div_cancel _ hn]
  exact ite_eq_right_iff.mpr (fun h ↦ (Nat.not_lt_zero _ h).elim)

private lemma blockSteps_succ_eq {n k jv : ℕ} (hn : 0 < n)
    (hj_lo : 3 * n * n ≤ jv) (hj_hi : jv < 3 * n * n + n) (hne : jv - 3 * n * n ≠ k % n) :
    blockSteps n (k + 1) jv = blockSteps n k jv := by
  dsimp only [blockSteps]
  rcases div_mod_succ_eq hn with ⟨hwrap, hdiv, hmod⟩ | ⟨hwrap, hdiv, hmod⟩
  · rw [hmod, hdiv]
    have hlt_rv : jv - 3 * n * n < k % n := by omega
    simp [hlt_rv]
  · rw [hmod, hdiv]
    have hiff : jv - 3 * n * n < k % n + 1 ↔ jv - 3 * n * n < k % n := by omega
    simp [hiff]

private lemma blockSteps_succ_hit {n k jv : ℕ} (hn : 0 < n) (heq : k % n = jv - 3 * n * n) :
    blockSteps n (k + 1) jv = k / n + 1 ∧ blockSteps n k jv = k / n := by
  constructor
  · dsimp only [blockSteps]
    rw [← heq]
    rcases div_mod_succ_eq hn with ⟨_, hdiv, hmod⟩ | ⟨_, hdiv, hmod⟩
    · rw [hmod, hdiv]; simp
    · rw [hmod, hdiv]; simp
  · dsimp only [blockSteps]
    rw [← heq]
    exact ite_eq_right_iff.mpr (fun h ↦ (Nat.lt_irrefl _ h).elim)

private lemma dyadicBlockMatrix_geIter {n : ℕ} (hn : 0 < n)
    (R : Fin (3 * n + 1) → Fin n → Fin n → ℝ) :
    ∀ k : ℕ, k ≤ 3 * n * n →
      ∀ i j : Fin (3 * n * n + n), k ≤ i.val → k ≤ j.val →
        Matrix.geIter (dyadicBlockMatrix n R) k i j =
          if hi : i.val < 3 * n * n then
            if _hj : j.val < 3 * n * n then
              dyadicBlockMatrix n R i j
            else
              if i.val % n = j.val - 3 * n * n then
                (1 / 2 : ℝ) ^ (blockSteps n k j.val + 1)
              else 0
          else
            if hj : j.val < 3 * n * n then
              dyadicBlockMatrix n R i j
            else
              R 0 ⟨i.val - 3 * n * n, by omega⟩ ⟨j.val - 3 * n * n, by omega⟩ -
                ∑ s ∈ Finset.range (blockSteps n k j.val),
                  R ⟨min (s + 1) (3 * n), by omega⟩
                    ⟨i.val - 3 * n * n, by omega⟩ ⟨j.val - 3 * n * n, by omega⟩ *
                    (1 / 2 : ℝ) ^ (s + 1)
  | 0, _, i, j, _, _ => by
      simp only [Matrix.geIter_zero, blockSteps_zero, zero_add, pow_one,
        Finset.range_zero, Finset.sum_empty, sub_zero]
      by_cases hi : i.val < 3 * n * n <;> by_cases hj : j.val < 3 * n * n
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]
        rw [dyadicBlockMatrix, Matrix.of_apply]
        simp [hi, hj]
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]
        rw [dyadicBlockMatrix, Matrix.of_apply]
        simp [hi, hj]
  | k + 1, hk, i, j, hik, hjk => by
      have hk_lt : k < 3 * n * n := Nat.lt_of_succ_le hk
      have hk_len : k < 3 * n * n + n := by omega
      have hki : k ≤ i.val := Nat.le_of_succ_le hik
      have hkj : k ≤ j.val := Nat.le_of_succ_le hjk
      have hk_mul : k < n * (3 * n) := by linarith [show 3 * n * n = n * (3 * n) by ring]
      have hk_div : k / n < 3 * n := Nat.div_lt_of_lt_mul hk_mul
      rw [Matrix.geIter_succ, Matrix.geStep_apply]
      have hlt : k < i.val ∧ k < j.val := ⟨hik, hjk⟩
      simp only [hk_len, hlt, and_self, ↓reduceDIte]
      have hpiv : Matrix.geIter (dyadicBlockMatrix n R) k ⟨k, hk_len⟩ ⟨k, hk_len⟩ = 1 := by
        rw [dyadicBlockMatrix_geIter hn R k hk_lt.le ⟨k, hk_len⟩ ⟨k, hk_len⟩ le_rfl le_rfl]
        simp only [hk_lt, ↓reduceDIte]
        rw [dyadicBlockMatrix, Matrix.of_apply]
        simp [hk_lt]
      rw [hpiv, div_one]
      have hrow_lt : ∀ j' : Fin (3 * n * n + n), k < j'.val → j'.val < 3 * n * n →
          Matrix.geIter (dyadicBlockMatrix n R) k ⟨k, hk_len⟩ j' = 0 := by
        intro j' hkj' hj'3
        rw [dyadicBlockMatrix_geIter hn R k hk_lt.le ⟨k, hk_len⟩ j' le_rfl hkj'.le]
        simp only [hk_lt, hj'3, ↓reduceDIte]
        rw [dyadicBlockMatrix, Matrix.of_apply]
        simp only [hk_lt, hj'3, ↓reduceDIte]
        split_ifs with hmod hdiv1 hdiv2
        · have h1 := Nat.div_add_mod j'.val n
          have h2 := Nat.div_add_mod k n
          rw [hdiv1] at h2
          omega
        · have h1 := Nat.div_add_mod j'.val n
          have h2 := Nat.div_add_mod k n
          have hmul_lt : n * (j'.val / n) < n * (k / n) := Nat.mul_lt_mul_of_pos_left hdiv2 hn
          omega
        · rfl
        · rfl
      by_cases hj : j.val < 3 * n * n
      · rw [hrow_lt j hjk hj, mul_zero, sub_zero,
          dyadicBlockMatrix_geIter hn R k hk_lt.le i j hki hkj]
        by_cases hi : i.val < 3 * n * n <;> simp [hi, hj]
      · have hkj_row : Matrix.geIter (dyadicBlockMatrix n R) k ⟨k, hk_len⟩ j =
            if k % n = j.val - 3 * n * n then (1 / 2 : ℝ) ^ (k / n + 1) else 0 := by
          rw [dyadicBlockMatrix_geIter hn R k hk_lt.le ⟨k, hk_len⟩ j le_rfl hkj]
          simp only [hk_lt, hj, ↓reduceDIte]
          by_cases hrv : k % n = j.val - 3 * n * n
          · simp only [hrv, ↓reduceIte, (blockSteps_succ_hit hn hrv).2]
          · simp only [hrv, ↓reduceIte]
        rw [hkj_row, dyadicBlockMatrix_geIter hn R k hk_lt.le i j hki hkj,
          dyadicBlockMatrix_geIter hn R k hk_lt.le i ⟨k, hk_len⟩ hki le_rfl]
        by_cases hi : i.val < 3 * n * n
        · simp only [hi, hk_lt, hj, ↓reduceDIte]
          by_cases hrv : k % n = j.val - 3 * n * n
          · obtain ⟨hbs1, hbs0⟩ := blockSteps_succ_hit hn hrv
            have hik_col : dyadicBlockMatrix n R i ⟨k, hk_len⟩ =
                if i.val % n = k % n then 1 / 2 else 0 := by
              rw [dyadicBlockMatrix, Matrix.of_apply]
              simp only [hi, hk_lt, ↓reduceDIte]
              split_ifs with hmod hdiv1 hdiv2
              · have h1 := Nat.div_add_mod i.val n
                have h2 := Nat.div_add_mod k n
                rw [hdiv1] at h1
                omega
              · rfl
              · have h1 := Nat.div_add_mod i.val n
                have h2 := Nat.div_add_mod k n
                have hmul_le : n * (i.val / n) ≤ n * (k / n) :=
                  Nat.mul_le_mul_left n (Nat.not_lt.mp hdiv2)
                omega
              · rfl
            rw [hik_col, hbs1, hbs0]
            simp only [ite_true]
            split_ifs
            · simp_all; ring
            · simp_all
            · simp_all
            · simp_all
          · have hrv' : j.val - 3 * n * n ≠ k % n := Ne.symm hrv
            rw [blockSteps_succ_eq hn (by omega) j.isLt hrv']
            simp only [hrv, ↓reduceIte, mul_zero, sub_zero]
        · simp only [hi, hk_lt, hj, ↓reduceDIte]
          by_cases hrv : k % n = j.val - 3 * n * n
          · obtain ⟨hbs1, hbs0⟩ := blockSteps_succ_hit hn hrv
            have hik_col : dyadicBlockMatrix n R i ⟨k, hk_len⟩ =
                R ⟨k / n + 1, by omega⟩ ⟨i.val - 3 * n * n, by omega⟩ ⟨k % n, Nat.mod_lt _ hn⟩ := by
              rw [dyadicBlockMatrix, Matrix.of_apply]
              simp only [hi, hk_lt, ↓reduceDIte]
            rw [hik_col, hbs1, hbs0, Finset.sum_range_succ]
            have hmin_eq : (⟨min (k / n + 1) (3 * n), by omega⟩ : Fin (3 * n + 1)) =
                ⟨k / n + 1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
            have hfin_eq : (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨j.val - 3 * n * n, by omega⟩ :=
              Fin.ext hrv
            rw [hmin_eq, hfin_eq]
            simp only [hrv, ↓reduceIte]
            ring
          · have hrv' : j.val - 3 * n * n ≠ k % n := Ne.symm hrv
            rw [blockSteps_succ_eq hn (by omega) j.isLt hrv']
            simp only [hrv, ↓reduceIte, mul_zero, sub_zero]

/-- `dyadicBlockMatrix n R` is partially completely pivoted through `3 * n * n` steps. -/
theorem dyadicBlockMatrix_partialCP {n : ℕ} (hn : 0 < n)
    {R : Fin (3 * n + 1) → Fin n → Fin n → ℝ} (hR : ∀ b i j, IsZeroOne (R b i j)) :
    PartialCP (3 * n * n) (dyadicBlockMatrix n R) := by
  refine ⟨Nat.le_add_right _ _, fun k hk ↦ ?_⟩
  have hge := dyadicBlockMatrix_geIter hn R k.val hk.le
  have hk_mul : k.val < n * (3 * n) := by linarith [show 3 * n * n = n * (3 * n) by ring]
  have hk_div : k.val / n < 3 * n := Nat.div_lt_of_lt_mul hk_mul
  have hpiv : Matrix.geIter (dyadicBlockMatrix n R) k.val k k = 1 := by
    rw [hge k k le_rfl le_rfl]
    simp only [hk, ↓reduceDIte]
    rw [dyadicBlockMatrix, Matrix.of_apply]
    simp [hk]
  refine ⟨by rw [hpiv]; exact one_ne_zero, fun i j hik hjk ↦ ?_⟩
  rw [hpiv, norm_one, hge i j hik hjk]
  by_cases hi : i.val < 3 * n * n
  · by_cases hj : j.val < 3 * n * n
    · simp only [hi, hj, ↓reduceDIte]
      exact isHalfZeroOne_norm_le_one (dyadicBlockMatrix_halfZeroOne hR i j)
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hmod : i.val % n = j.val - 3 * n * n
      · rw [ite_eq_left hmod, Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      · rw [ite_eq_right hmod, norm_zero]
        exact zero_le_one
  · by_cases hj : j.val < 3 * n * n
    · simp only [hi, hj, ↓reduceDIte]
      exact isHalfZeroOne_norm_le_one (dyadicBlockMatrix_halfZeroOne hR i j)
    · simp only [hi, hj, ↓reduceDIte]
      set steps := blockSteps n k.val j.val
      have hsteps_le : steps ≤ 3 * n := by dsimp only [steps, blockSteps]; split_ifs <;> omega
      set S := ∑ s ∈ Finset.range steps,
        R ⟨min (s + 1) (3 * n), by omega⟩ ⟨i.val - 3 * n * n, by omega⟩
          ⟨j.val - 3 * n * n, by omega⟩ * (1 / 2 : ℝ) ^ (s + 1)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ by
        rcases hR ⟨min (s + 1) (3 * n), by omega⟩ ⟨i.val - 3 * n * n, by omega⟩
            ⟨j.val - 3 * n * n, by omega⟩ with h0 | h1
        · simp [h0]
        · rw [h1]; positivity
      have hS_le : S ≤ 1 := by
        have hterm : ∀ s ∈ Finset.range steps,
            R ⟨min (s + 1) (3 * n), by omega⟩ ⟨i.val - 3 * n * n, by omega⟩
              ⟨j.val - 3 * n * n, by omega⟩ * (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2 : ℝ) ^ (s + 1) := by
          intro s _
          rcases hR ⟨min (s + 1) (3 * n), by omega⟩ ⟨i.val - 3 * n * n, by omega⟩
              ⟨j.val - 3 * n * n, by omega⟩ with h0 | h1
          · rw [h0, zero_mul]; positivity
          · rw [h1, one_mul]
        have hgeom : ∑ s ∈ Finset.range steps, (1 / 2 : ℝ) ^ (s + 1) =
            1 - (1 / 2 : ℝ) ^ steps := by
          induction steps with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
        have hsum_le := Finset.sum_le_sum hterm
        rw [hgeom] at hsum_le
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) steps]
      rw [Real.norm_eq_abs, abs_le]
      rcases hR 0 ⟨i.val - 3 * n * n, by omega⟩ ⟨j.val - 3 * n * n, by omega⟩ with hr0 | hr1
      · rw [hr0]; constructor <;> linarith
      · rw [hr1]; constructor <;> linarith

/-- After `3 * n * n` steps, the trailing `n × n` submatrix of `dyadicBlockMatrix n R` equals the
`3n`-bit dyadic expansion matrix. -/
theorem dyadicBlockMatrix_submatrix_end {n : ℕ} (hn : 0 < n)
    (R : Fin (3 * n + 1) → Fin n → Fin n → ℝ) :
    trailingSubmatrix (3 * n * n) n rfl
      (Matrix.geIter (dyadicBlockMatrix n R) (3 * n * n)) =
      Matrix.of fun i j : Fin n ↦
        R 0 i j - ∑ s : Fin (3 * n), R s.succ i j * (1 / 2 : ℝ) ^ (s.val + 1) := by
  ext i j
  rw [trailingSubmatrix_apply, dyadicBlockMatrix_geIter hn R (3 * n * n) le_rfl
    ⟨3 * n * n + i.val, by omega⟩ ⟨3 * n * n + j.val, by omega⟩
    (by simp) (by simp)]
  have hi : ¬ 3 * n * n + i.val < 3 * n * n := by omega
  have hj : ¬ 3 * n * n + j.val < 3 * n * n := by omega
  simp only [hi, hj, ↓reduceDIte, blockSteps_end hn, Nat.add_sub_cancel_left, Matrix.of_apply]
  let g : ℕ → ℝ := fun s ↦
    R ⟨min (s + 1) (3 * n), by omega⟩ i j * (1 / 2 : ℝ) ^ (s + 1)
  have hsum : ∑ s ∈ Finset.range (3 * n), g s =
      ∑ s : Fin (3 * n), R s.succ i j * (1 / 2 : ℝ) ^ (s.val + 1) := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [g]
    have hs : s.val < 3 * n := s.isLt
    congr 2
    exact Fin.ext (Nat.min_eq_left (by omega))
  change R 0 i j - ∑ s ∈ Finset.range (3 * n), g s = _
  rw [hsum]

end RestrictGadgets

end Papers.arxiv_2303_04892
