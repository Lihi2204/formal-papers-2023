module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. M. Danish Lohani, Ashutosh Tiwari, Mohd
   Shoaib Khan, "Spatial Metric Space for Pattern Recognition Problems", arXiv:2312.12020,
   https://arxiv.org/abs/2312.12020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12020/README.md.
-/

public import PaperLib.Analysis.SequenceSpace.DoubleSequenceBV.Basic
public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Difference and Novel Divided Difference Operators on AIFS Sequences

This module formalizes Section 3.1 of Q. M. Danish Lohani, Ashutosh Tiwari, and
Mohd Shoaib Khan, *"Spatial Metric Space for Pattern Recognition Problems"* (`arXiv:2312.12020`).

Using 0-indexed sequences `y : ℕ → G` for `(y_k)_{k=1}^∞` with zero boundary `seqZeroPad y 0 = 0`
(`y_0 = 0`) and `seqZeroPad y (n + 1) = y n`, we establish:

1. **Ordinary difference operator** (`Papers.arxiv_2312_12020.seqZeroPad`,
   `Papers.arxiv_2312_12020.diffOp`): linearity, telescoping prefix sums, kernel
   characterization, and subtractiveness on AIFS sequences
   (`Papers.arxiv_2312_12020.diffOp_aifs_sub`).
2. **Novel divided difference operator** (`Papers.arxiv_2312_12020.novelPairDiff`,
   `Papers.arxiv_2312_12020.novelDivDiff`): linearity, subtractiveness on AIFS sequences
   (`Papers.arxiv_2312_12020.novelDivDiff_aifs_sub`), decomposition via `diffOp`
   (`Papers.arxiv_2312_12020.novelDivDiff_eq_diffOp_sub`), and identification with the row-`0`
   slice of `DoubleSequenceBV.delta11` (`Papers.arxiv_2312_12020.novelDivDiff_eq_delta11`).
3. **Kernel characterization and AIFS witnesses**
   (`Papers.arxiv_2312_12020.novelDivDiff_eq_zero_iff`,
   `Papers.arxiv_2312_12020.novelDivDiff_succ_eq_zero_iff`,
   `Papers.arxiv_2312_12020.exists_aifs_nonconst_novelDivDiff_ne_zero`,
   `Papers.arxiv_2312_12020.exists_aifs_nonconst_novelDivDiff_eq_zero`).

## Main declarations

- `Papers.arxiv_2312_12020.seqZeroPad`, `Papers.arxiv_2312_12020.diffOp`,
  `Papers.arxiv_2312_12020.diffOp_sub`, `Papers.arxiv_2312_12020.diffOp_aifs_sub`,
  `Papers.arxiv_2312_12020.sum_range_diffOp`, `Papers.arxiv_2312_12020.diffOp_eq_zero_iff`,
  `Papers.arxiv_2312_12020.diffOp_succ_eq_zero_iff`.
- `Papers.arxiv_2312_12020.novelPairDiff`, `Papers.arxiv_2312_12020.novelPairDiff_fst_zero`,
  `Papers.arxiv_2312_12020.novelPairDiff_zero_snd`,
  `Papers.arxiv_2312_12020.novelPairDiff_eq_diffOp_sub`.
- `Papers.arxiv_2312_12020.novelDivDiff`, `Papers.arxiv_2312_12020.novelDivDiff_sub`,
  `Papers.arxiv_2312_12020.novelDivDiff_aifs_sub`,
  `Papers.arxiv_2312_12020.novelDivDiff_eq_diffOp_sub`,
  `Papers.arxiv_2312_12020.novelDivDiff_eq_delta11`.
- `Papers.arxiv_2312_12020.novelDivDiff_eq_zero_iff`,
  `Papers.arxiv_2312_12020.novelDivDiff_succ_eq_zero_iff`,
  `Papers.arxiv_2312_12020.exists_aifs_nonconst_novelDivDiff_ne_zero`,
  `Papers.arxiv_2312_12020.exists_aifs_nonconst_novelDivDiff_eq_zero`.

## Source correspondence

All citations refer to Section 3.1 of `main.tex`
(`arXiv:2312.12020`):

- Definition 3.1 (lines 471–480, ordinary difference operator `Δ` with `y_0 = 0`):
  `Papers.arxiv_2312_12020.seqZeroPad`, `Papers.arxiv_2312_12020.diffOp`,
  `Papers.arxiv_2312_12020.diffOp_sub`.
- Theorem 3.1 (lines 483–498, `Δ(ỹ - x̃) = Δỹ - Δx̃`):
  `Papers.arxiv_2312_12020.diffOp_sub`, `Papers.arxiv_2312_12020.diffOp_aifs_sub`.
- Definition 3.2 (lines 503–514, bivariate divided difference operator `Δ_{11}`):
  `DoubleSequenceBV.delta11`, linked via `Papers.arxiv_2312_12020.novelDivDiff_eq_delta11`.
- Definitions 3.3–3.4 (lines 517–540, novel divided difference operator `Δ_{11}^1` with
  `μ_0 = ν_0 = 0`): `Papers.arxiv_2312_12020.novelPairDiff`,
  `Papers.arxiv_2312_12020.novelDivDiff`,
  `Papers.arxiv_2312_12020.novelPairDiff_eq_diffOp_sub`,
  `Papers.arxiv_2312_12020.novelDivDiff_eq_diffOp_sub`.
- Theorem 3.2 (`\label{thm3.2}`, lines 542–559, `Δ_{11}^1(ỹ - x̃) = Δ_{11}^1 ỹ - Δ_{11}^1 x̃`):
  `Papers.arxiv_2312_12020.novelDivDiff_sub`, `Papers.arxiv_2312_12020.novelDivDiff_aifs_sub`.

## Formalization Notes

None in Section 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

section SeqZeroPad

/-- Extend a sequence `y : ℕ → G` by zero at index `0`, placing `y n` at `n + 1` so that
0-indexed sequences match 1-indexed sequences `(y_k)_{k=1}^∞` with boundary condition `y_0 = 0`. -/
def seqZeroPad {G : Type*} [Zero G] (y : ℕ → G) : ℕ → G
  | 0 => 0
  | n + 1 => y n

/-- Evaluation of `seqZeroPad` at the boundary index `0`. -/
@[simp, grind =] theorem seqZeroPad_zero_arg {G : Type*} [Zero G] (y : ℕ → G) :
    seqZeroPad y 0 = 0 := rfl

/-- Evaluation of `seqZeroPad` at a successor index `n + 1`. -/
@[simp, grind =] theorem seqZeroPad_succ {G : Type*} [Zero G] (y : ℕ → G) (n : ℕ) :
    seqZeroPad y (n + 1) = y n := rfl

/-- Zero-padding the zero sequence yields the zero sequence. -/
@[simp, grind =] theorem seqZeroPad_zero {G : Type*} [Zero G] :
    seqZeroPad (0 : ℕ → G) = 0 := by
  ext (_ | n) <;> rfl

/-- Zero-padding preserves pointwise addition of sequences. -/
@[simp, grind =] theorem seqZeroPad_add {G : Type*} [AddZeroClass G] (x y : ℕ → G) :
    seqZeroPad (x + y) = seqZeroPad x + seqZeroPad y := by
  ext (_ | n) <;> simp

/-- Zero-padding commutes with pointwise negation of sequences. -/
@[simp, grind =] theorem seqZeroPad_neg {G : Type*} [AddGroup G] (y : ℕ → G) :
    seqZeroPad (-y) = -seqZeroPad y := by
  ext (_ | n) <;> simp

/-- Zero-padding preserves pointwise subtraction of sequences. -/
@[simp, grind =] theorem seqZeroPad_sub {G : Type*} [AddGroup G] (x y : ℕ → G) :
    seqZeroPad (x - y) = seqZeroPad x - seqZeroPad y := by
  ext (_ | n) <;> simp

/-- Zero-padding commutes with scalar multiplication. -/
@[simp, grind =] theorem seqZeroPad_smul {R M : Type*} [Zero M] [SMulZeroClass R M]
    (r : R) (y : ℕ → M) : seqZeroPad (r • y) = r • seqZeroPad y := by
  ext (_ | n) <;> simp

end SeqZeroPad

section DiffOp

/-- The ordinary backward difference operator `Δ` on `y : ℕ → G` with zero boundary `y_0 = 0`:
`diffOp y k = seqZeroPad y (k + 1) - seqZeroPad y k`. -/
def diffOp {G : Type*} [AddCommGroup G] (y : ℕ → G) (k : ℕ) : G :=
  seqZeroPad y (k + 1) - seqZeroPad y k

/-- Unfolding formula for `diffOp`. -/
theorem diffOp_def {G : Type*} [AddCommGroup G] (y : ℕ → G) (k : ℕ) :
    diffOp y k = seqZeroPad y (k + 1) - seqZeroPad y k := rfl

/-- At index `0`, `diffOp y 0` equals `y 0` due to `y_0 = 0`. -/
@[simp, grind =] theorem diffOp_zero_idx {G : Type*} [AddCommGroup G] (y : ℕ → G) :
    diffOp y 0 = y 0 := by simp [diffOp_def]

/-- At index `k + 1`, `diffOp y (k + 1)` equals `y (k + 1) - y k`. -/
@[simp, grind =] theorem diffOp_succ_idx {G : Type*} [AddCommGroup G] (y : ℕ → G) (k : ℕ) :
    diffOp y (k + 1) = y (k + 1) - y k := by simp [diffOp_def]

/-- The ordinary difference operator sends `0` to `0`. -/
@[simp, grind =] theorem diffOp_zero {G : Type*} [AddCommGroup G] :
    diffOp (0 : ℕ → G) = 0 := by ext k; simp [diffOp_def]

/-- The ordinary difference operator preserves pointwise addition. -/
@[simp, grind =] theorem diffOp_add {G : Type*} [AddCommGroup G] (y x : ℕ → G) :
    diffOp (y + x) = diffOp y + diffOp x := by
  ext k; simp only [diffOp_def, seqZeroPad_add, Pi.add_apply]; abel

/-- The ordinary difference operator commutes with pointwise negation. -/
@[simp, grind =] theorem diffOp_neg {G : Type*} [AddCommGroup G] (y : ℕ → G) :
    diffOp (-y) = -diffOp y := by
  ext k; simp only [diffOp_def, seqZeroPad_neg, Pi.neg_apply]; abel

/-- The ordinary difference operator distributes over sequence subtraction:
`diffOp (y - x) = diffOp y - diffOp x`. -/
@[simp, grind =] theorem diffOp_sub {G : Type*} [AddCommGroup G] (y x : ℕ → G) :
    diffOp (y - x) = diffOp y - diffOp x := by
  ext k; simp only [diffOp_def, seqZeroPad_sub, Pi.sub_apply]; abel

/-- The ordinary difference operator commutes with scalar multiplication. -/
@[simp, grind =] theorem diffOp_smul {R M : Type*} [AddCommGroup M] [DistribSMul R M]
    (r : R) (y : ℕ → M) : diffOp (r • y) = r • diffOp y := by
  ext k; simp only [diffOp_def, seqZeroPad_smul, Pi.smul_apply, smul_sub]

/-- Distributive law of `diffOp` over pointwise subtraction of two-dimensional AIFS sequences
`y, x : IntuitionisticFuzzy.AIFS ℕ`. -/
theorem diffOp_aifs_sub (y x : IntuitionisticFuzzy.AIFS ℕ) :
    diffOp ((fun k ↦ (y.mem k, y.nonMem k)) - (fun k ↦ (x.mem k, x.nonMem k))) =
      diffOp (fun k ↦ (y.mem k, y.nonMem k)) - diffOp (fun k ↦ (x.mem k, x.nonMem k)) :=
  diffOp_sub _ _

/-- Telescoping prefix sum identity: summing `diffOp y k` for `k < n + 1` recovers `y n`. -/
theorem sum_range_diffOp {G : Type*} [AddCommGroup G] (y : ℕ → G) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), diffOp y k = y n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, diffOp_succ_idx]; abel

/-- With zero boundary `y_0 = 0`, `diffOp y = 0` holds if and only if `y = 0`. -/
theorem diffOp_eq_zero_iff {G : Type*} [AddCommGroup G] {y : ℕ → G} :
    diffOp y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact diffOp_zero⟩
  ext n
  rw [← sum_range_diffOp y n, h]
  simp

/-- All positive-step differences `diffOp y (k + 1)` vanish if and only if `y` is constant. -/
theorem diffOp_succ_eq_zero_iff {G : Type*} [AddCommGroup G] {y : ℕ → G} :
    (∀ k, diffOp y (k + 1) = 0) ↔ ∀ k, y k = y 0 := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ by rw [diffOp_succ_idx, h (k + 1), h k, sub_self]⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : y (k + 1) - y k = 0 := by simpa only [diffOp_succ_idx] using h k
    rw [sub_eq_zero.mp hk, ih]

end DiffOp

section NovelPairDiff

/-- Two-point step difference `Δ_{11}^1(cur, prev) = cur.1 - prev.1 + prev.2 - cur.2` on pairs
`(μ, ν) ∈ ℝ × ℝ`. -/
def novelPairDiff (cur prev : ℝ × ℝ) : ℝ :=
  cur.1 - prev.1 + prev.2 - cur.2

/-- Unfolding formula for `novelPairDiff`. -/
theorem novelPairDiff_def (cur prev : ℝ × ℝ) :
    novelPairDiff cur prev = cur.1 - prev.1 + prev.2 - cur.2 := rfl

/-- Evaluating `novelPairDiff` at `0` in both arguments gives `0`. -/
@[simp, grind =] theorem novelPairDiff_zero : novelPairDiff 0 0 = 0 := by
  simp [novelPairDiff_def]

/-- `novelPairDiff` is additive jointly in `(cur, prev)`. -/
@[simp, grind =] theorem novelPairDiff_add (cur₁ cur₂ prev₁ prev₂ : ℝ × ℝ) :
    novelPairDiff (cur₁ + cur₂) (prev₁ + prev₂) =
      novelPairDiff cur₁ prev₁ + novelPairDiff cur₂ prev₂ := by
  simp only [novelPairDiff_def, Prod.fst_add, Prod.snd_add]; linarith

/-- `novelPairDiff` commutes with simultaneous negation of `(cur, prev)`. -/
@[simp, grind =] theorem novelPairDiff_neg (cur prev : ℝ × ℝ) :
    novelPairDiff (-cur) (-prev) = -novelPairDiff cur prev := by
  simp only [novelPairDiff_def, Prod.fst_neg, Prod.snd_neg]; linarith

/-- `novelPairDiff` preserves simultaneous subtraction in `(cur, prev)`. -/
@[simp, grind =] theorem novelPairDiff_sub (cur₁ cur₂ prev₁ prev₂ : ℝ × ℝ) :
    novelPairDiff (cur₁ - cur₂) (prev₁ - prev₂) =
      novelPairDiff cur₁ prev₁ - novelPairDiff cur₂ prev₂ := by
  simp only [novelPairDiff_def, Prod.fst_sub, Prod.snd_sub]; linarith

/-- `novelPairDiff` commutes with simultaneous scalar multiplication on `(cur, prev)`. -/
@[simp, grind =] theorem novelPairDiff_smul {R : Type*} [DistribSMul R ℝ]
    (r : R) (cur prev : ℝ × ℝ) :
    novelPairDiff (r • cur) (r • prev) = r • novelPairDiff cur prev := by
  simp only [novelPairDiff_def, Prod.smul_fst, Prod.smul_snd, smul_add, smul_sub]

/-- Along the membership axis `(a, 0)` and `(b, 0)`, `novelPairDiff` reduces to `a - b`. -/
@[simp, grind =] theorem novelPairDiff_fst_zero (a b : ℝ) :
    novelPairDiff (a, 0) (b, 0) = a - b := by simp [novelPairDiff_def]

/-- Along the non-membership axis `(0, a)` and `(0, b)`, `novelPairDiff` reduces to `b - a`. -/
@[simp, grind =] theorem novelPairDiff_zero_snd (a b : ℝ) :
    novelPairDiff (0, a) (0, b) = b - a := by simp [novelPairDiff_def]

/-- Algebraic rearrangement expressing `novelPairDiff cur prev` as the difference between the
first-coordinate step `cur.1 - prev.1` and the second-coordinate step `cur.2 - prev.2`. -/
theorem novelPairDiff_eq_diffOp_sub (cur prev : ℝ × ℝ) :
    novelPairDiff cur prev = (cur.1 - prev.1) - (cur.2 - prev.2) := by
  rw [novelPairDiff_def]; linarith

end NovelPairDiff

section NovelDivDiff

/-- The novel divided difference operator `Δ_{11}^1` on `y : ℕ → ℝ × ℝ` with zero boundary
`μ_0 = ν_0 = 0`: `novelDivDiff y k = novelPairDiff (seqZeroPad y (k + 1)) (seqZeroPad y k)`. -/
def novelDivDiff (y : ℕ → ℝ × ℝ) (k : ℕ) : ℝ :=
  novelPairDiff (seqZeroPad y (k + 1)) (seqZeroPad y k)

/-- Unfolding formula for `novelDivDiff`. -/
theorem novelDivDiff_def (y : ℕ → ℝ × ℝ) (k : ℕ) :
    novelDivDiff y k = novelPairDiff (seqZeroPad y (k + 1)) (seqZeroPad y k) := rfl

/-- At index `0`, `novelDivDiff y 0` equals `(y 0).1 - (y 0).2` via `μ_0 = ν_0 = 0`. -/
@[simp, grind =] theorem novelDivDiff_zero_idx (y : ℕ → ℝ × ℝ) :
    novelDivDiff y 0 = (y 0).1 - (y 0).2 := by simp [novelDivDiff_def, novelPairDiff_def]

/-- At index `k + 1`, `novelDivDiff y (k + 1)` equals
`(y (k + 1)).1 - (y k).1 + (y k).2 - (y (k + 1)).2`. -/
@[simp, grind =] theorem novelDivDiff_succ_idx (y : ℕ → ℝ × ℝ) (k : ℕ) :
    novelDivDiff y (k + 1) = (y (k + 1)).1 - (y k).1 + (y k).2 - (y (k + 1)).2 := by
  simp [novelDivDiff_def, novelPairDiff_def]

/-- The novel divided difference operator sends `0` to `0`. -/
@[simp, grind =] theorem novelDivDiff_zero : novelDivDiff 0 = 0 := by
  ext k; simp [novelDivDiff_def]

/-- The novel divided difference operator preserves pointwise addition. -/
@[simp, grind =] theorem novelDivDiff_add (y x : ℕ → ℝ × ℝ) :
    novelDivDiff (y + x) = novelDivDiff y + novelDivDiff x := by
  ext k; simp [novelDivDiff_def]

/-- The novel divided difference operator commutes with pointwise negation. -/
@[simp, grind =] theorem novelDivDiff_neg (y : ℕ → ℝ × ℝ) :
    novelDivDiff (-y) = -novelDivDiff y := by
  ext k; simp [novelDivDiff_def]

/-- The novel divided difference operator distributes over sequence subtraction:
`novelDivDiff (y - x) = novelDivDiff y - novelDivDiff x`. -/
@[simp, grind =] theorem novelDivDiff_sub (y x : ℕ → ℝ × ℝ) :
    novelDivDiff (y - x) = novelDivDiff y - novelDivDiff x := by
  ext k; simp [novelDivDiff_def]

/-- The novel divided difference operator commutes with scalar multiplication. -/
@[simp, grind =] theorem novelDivDiff_smul {R : Type*} [DistribSMul R ℝ]
    (r : R) (y : ℕ → ℝ × ℝ) : novelDivDiff (r • y) = r • novelDivDiff y := by
  ext (_ | k) <;> simp [novelDivDiff_def, novelPairDiff_def, smul_add, smul_sub]

/-- Distributive law of `novelDivDiff` over pointwise subtraction of two-dimensional AIFS
sequences `y, x : IntuitionisticFuzzy.AIFS ℕ`. -/
theorem novelDivDiff_aifs_sub (y x : IntuitionisticFuzzy.AIFS ℕ) :
    novelDivDiff ((fun k ↦ (y.mem k, y.nonMem k)) - (fun k ↦ (x.mem k, x.nonMem k))) =
      novelDivDiff (fun k ↦ (y.mem k, y.nonMem k)) -
        novelDivDiff (fun k ↦ (x.mem k, x.nonMem k)) :=
  novelDivDiff_sub _ _

/-- `novelDivDiff` decomposes as the difference between `diffOp` on the first coordinate and
`diffOp` on the second coordinate. -/
theorem novelDivDiff_eq_diffOp_sub (y : ℕ → ℝ × ℝ) (k : ℕ) :
    novelDivDiff y k = diffOp (fun j ↦ (y j).1) k - diffOp (fun j ↦ (y j).2) k := by
  cases k with
  | zero => simp
  | succ k => simp only [novelDivDiff_succ_idx, diffOp_succ_idx]; linarith

/-- `novelDivDiff y` coincides with `diffOp` applied to `j ↦ (y j).1 - (y j).2`. -/
theorem novelDivDiff_eq_diffOp_fst_sub_snd (y : ℕ → ℝ × ℝ) (k : ℕ) :
    novelDivDiff y k = diffOp (fun j ↦ (y j).1 - (y j).2) k := by
  rw [novelDivDiff_eq_diffOp_sub, ← Pi.sub_apply, ← diffOp_sub]; rfl

/-- Exact bridge to `DoubleSequenceBV.delta11`: `novelDivDiff y k` equals `delta11` at `(0, k)`
of the double sequence supported on row `0` with entries `(y n).1 - (y n).2`. -/
theorem novelDivDiff_eq_delta11 (y : ℕ → ℝ × ℝ) (k : ℕ) :
    novelDivDiff y k =
      DoubleSequenceBV.delta11
        (fun p : ℕ × ℕ ↦ if p.1 = 0 then (y p.2).1 - (y p.2).2 else 0) (0, k) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [novelDivDiff_succ_idx, DoubleSequenceBV.delta11_zero_succ, ↓reduceIte]; linarith

/-- With zero boundary `μ_0 = ν_0 = 0`, `novelDivDiff y = 0` holds if and only if
`(y k).1 - (y k).2 = 0` for all `k` (i.e., `μ - ν` vanishes identically). -/
theorem novelDivDiff_eq_zero_iff {y : ℕ → ℝ × ℝ} :
    novelDivDiff y = 0 ↔ ∀ k, (y k).1 - (y k).2 = 0 := by
  have hfun : novelDivDiff y = diffOp (fun j ↦ (y j).1 - (y j).2) :=
    funext (novelDivDiff_eq_diffOp_fst_sub_snd y)
  rw [hfun, diffOp_eq_zero_iff, funext_iff]; rfl

/-- All positive-step values `novelDivDiff y (k + 1)` vanish if and only if `(y k).1 - (y k).2`
is constant in `k`. -/
theorem novelDivDiff_succ_eq_zero_iff {y : ℕ → ℝ × ℝ} :
    (∀ k, novelDivDiff y (k + 1) = 0) ↔ ∀ k, (y k).1 - (y k).2 = (y 0).1 - (y 0).2 := by
  simp_rw [novelDivDiff_eq_diffOp_fst_sub_snd]
  exact diffOp_succ_eq_zero_iff

/-- Positive AIFS witness: there exists a non-constant sequence `A : IntuitionisticFuzzy.AIFS ℕ`
on which `novelDivDiff` does not vanish. -/
theorem exists_aifs_nonconst_novelDivDiff_ne_zero :
    ∃ A : IntuitionisticFuzzy.AIFS ℕ,
      (∃ k, (A.mem (k + 1), A.nonMem (k + 1)) ≠ (A.mem k, A.nonMem k)) ∧
        novelDivDiff (fun k ↦ (A.mem k, A.nonMem k)) ≠ 0 := by
  refine ⟨{ mem := fun k ↦ if k = 0 then 1 else 0
            nonMem := fun _ ↦ 0
            mem_nonneg := fun k ↦ by split_ifs <;> linarith
            nonMem_nonneg := fun _ ↦ le_refl 0
            mem_add_nonMem_le_one := fun k ↦ by split_ifs <;> linarith }, ⟨0, ?_⟩, ?_⟩
  · intro h
    have h1 : (0 : ℝ) = 1 := congr_arg Prod.fst h
    linarith
  · intro h
    have h0 := congr_fun h 0
    simp only [novelDivDiff_zero_idx, ↓reduceIte, sub_zero, Pi.zero_apply] at h0
    linarith

/-- Negative AIFS witness: there exists a strictly non-constant sequence
`A : IntuitionisticFuzzy.AIFS ℕ` (with `A.mem` injective) whose `novelDivDiff` vanishes
identically because `A.mem k = A.nonMem k` for every `k`. -/
theorem exists_aifs_nonconst_novelDivDiff_eq_zero :
    ∃ A : IntuitionisticFuzzy.AIFS ℕ,
      Function.Injective A.mem ∧ novelDivDiff (fun k ↦ (A.mem k, A.nonMem k)) = 0 := by
  refine ⟨{ mem := fun k ↦ 1 / ((k : ℝ) + 2)
            nonMem := fun k ↦ 1 / ((k : ℝ) + 2)
            mem_nonneg := fun k ↦ by positivity
            nonMem_nonneg := fun k ↦ by positivity
            mem_add_nonMem_le_one := fun k ↦ by
              have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              rw [← two_mul, mul_one_div]
              exact (div_le_one (by positivity)).mpr hk }, ?_, ?_⟩
  · intro i j hij
    have hinv : ((i : ℝ) + 2)⁻¹ = ((j : ℝ) + 2)⁻¹ := by simpa only [one_div] using hij
    have heq : (i : ℝ) + 2 = (j : ℝ) + 2 := inv_inj.mp hinv
    exact Nat.cast_injective (R := ℝ) (by linarith)
  · exact novelDivDiff_eq_zero_iff.mpr fun _ ↦ sub_self _

end NovelDivDiff

end Papers.arxiv_2312_12020
