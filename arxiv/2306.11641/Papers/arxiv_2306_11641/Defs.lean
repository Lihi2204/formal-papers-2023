module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cathy Yuanchen Li, Emily Wenger, Zeyuan
   Allen-Zhu, Francois Charton, Kristin Lauter, "SALSA VERDE: a machine learning attack on
   Learning With Errors with sparse small secrets", arXiv:2306.11641,
   https://arxiv.org/abs/2306.11641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core LWE, Secret Distribution, and Lattice Preprocessing Definitions

Core data structures and predicates for the formalization of *SALSA VERDE: a machine learning
attack on Learning With Errors with sparse small secrets* (`arXiv:2306.11641`).

## Main definitions

* `Papers.arxiv_2306_11641.IsBinarySecret`, `Papers.arxiv_2306_11641.IsTernarySecret`:
  binary (`{0, 1}`) and ternary (`{-1, 0, 1}`) secret vectors (§1, §3, `main.tex:330`).
* `Papers.arxiv_2306_11641.secretSparsity`: sparsity fraction `h / n` (`main.tex:328`).
* `Papers.arxiv_2306_11641.LweSample`, `Papers.arxiv_2306_11641.LweBatch`: modular LWE
  samples and batches bridged to `Cslib.Crypto.LWE.publicMatrix` (§1, `main.tex:141–142`).
* `Papers.arxiv_2306_11641.noModResidual`, `Papers.arxiv_2306_11641.IsNoMod`,
  `Papers.arxiv_2306_11641.noModFraction`: the centered modular residual `x = a · s - b` and
  the `NoMod` criterion `|x| < q / 2` (§5, `main.tex:492–494`).

## Main results

* `Papers.arxiv_2306_11641.sum_sq_eq_hammingNorm_of_isTernary`: for any ternary (in particular
  binary) secret `s`, `∑ i, (s i) ^ 2 = hammingNorm s`.
* `Papers.arxiv_2306_11641.LweBatch.publicMatrix_eq`: links `LweBatch.Satisfies` directly to
  `Cslib.Crypto.LWE.publicMatrix`.
* `Papers.arxiv_2306_11641.isNoMod_iff_abs_lt_half`: equivalence between `IsNoMod` and the
  real inequality `|noModResidual| < q / 2`.
-/

public section

namespace Papers.arxiv_2306_11641

open scoped Matrix

/-! ### Secret distributions and sparsity -/

/-- A binary secret vector `s ∈ {0, 1}^n` (`main.tex:157,330`). -/
def IsBinarySecret {n : ℕ} (s : Fin n → ℤ) : Prop :=
  ∀ i, s i = 0 ∨ s i = 1

/-- A ternary secret vector `s ∈ {-1, 0, 1}^n` (`main.tex:160,330`). -/
def IsTernarySecret {n : ℕ} (s : Fin n → ℤ) : Prop :=
  ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1

/-- Characterization of binary secrets coordinatewise. -/
theorem isBinarySecret_iff {n : ℕ} {s : Fin n → ℤ} :
    IsBinarySecret s ↔ ∀ i, s i = 0 ∨ s i = 1 := Iff.rfl

/-- Characterization of ternary secrets coordinatewise. -/
theorem isTernarySecret_iff {n : ℕ} {s : Fin n → ℤ} :
    IsTernarySecret s ↔ ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1 := Iff.rfl

/-- Every binary secret is a ternary secret. -/
theorem IsBinarySecret.isTernarySecret {n : ℕ} {s : Fin n → ℤ} (hs : IsBinarySecret s) :
    IsTernarySecret s := by
  intro i
  rcases hs i with h0 | h1
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)

/-- Negating a ternary secret preserves the ternary property. -/
theorem IsTernarySecret.neg {n : ℕ} {s : Fin n → ℤ} (hs : IsTernarySecret s) :
    IsTernarySecret (-s) := by
  intro i
  rcases hs i with hm | h0 | h1
  · exact Or.inr (Or.inr (by simp [hm]))
  · exact Or.inr (Or.inl (by simp [h0]))
  · exact Or.inl (by simp [h1])

/-- Secret sparsity `h / n`, where `h = hammingNorm s` is the number of nonzero entries
(`main.tex:328`). -/
noncomputable def secretSparsity {n : ℕ} (s : Fin n → ℤ) : ℝ :=
  (hammingNorm s : ℝ) / n

/-- Secret sparsity is nonnegative. -/
theorem secretSparsity_nonneg {n : ℕ} (s : Fin n → ℤ) : 0 ≤ secretSparsity s := by
  unfold secretSparsity
  positivity

/-- Secret sparsity is at most `1`. -/
theorem secretSparsity_le_one {n : ℕ} (s : Fin n → ℤ) : secretSparsity s ≤ 1 := by
  unfold secretSparsity
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_one hpos]
    exact_mod_cast (by simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := s))

/-- Every nonzero entry of a ternary secret has square `1`. -/
theorem IsTernarySecret.sq_eq_one_of_ne_zero {n : ℕ} {s : Fin n → ℤ}
    (hs : IsTernarySecret s) {i : Fin n} (hi : s i ≠ 0) : s i ^ 2 = 1 := by
  rcases hs i with hm | h0 | h1
  · rw [hm]; norm_num
  · exact absurd h0 hi
  · rw [h1]; norm_num

/-- For any ternary secret `s`, the squared `ℓ²` norm equals the number of nonzero entries
`hammingNorm s` (`main.tex:538,545`). -/
theorem sum_sq_eq_hammingNorm_of_isTernary {n : ℕ} {s : Fin n → ℤ}
    (hs : IsTernarySecret s) : ∑ i : Fin n, s i ^ 2 = (hammingNorm s : ℤ) := by
  have hterm : ∀ i : Fin n, s i ^ 2 = if s i ≠ 0 then (1 : ℤ) else 0 := by
    intro i
    by_cases hi : s i ≠ 0
    · simp [hi, hs.sq_eq_one_of_ne_zero hi]
    · push Not at hi
      simp [hi]
  simp only [hterm, Finset.sum_boole, hammingNorm]

/-- Real-valued version of `sum_sq_eq_hammingNorm_of_isTernary`. -/
theorem sum_sq_real_eq_hammingNorm_of_isTernary {n : ℕ} {s : Fin n → ℤ}
    (hs : IsTernarySecret s) :
    ∑ i : Fin n, (s i : ℝ) ^ 2 = (hammingNorm s : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (sum_sq_eq_hammingNorm_of_isTernary hs)
  simpa using h

/-- For any binary secret `s`, the squared `ℓ²` norm equals its Hamming weight `hammingNorm s`. -/
theorem sum_sq_eq_hammingNorm_of_isBinary {n : ℕ} {s : Fin n → ℤ}
    (hs : IsBinarySecret s) : ∑ i : Fin n, s i ^ 2 = (hammingNorm s : ℤ) :=
  sum_sq_eq_hammingNorm_of_isTernary hs.isTernarySecret

/-- Real-valued version of `sum_sq_eq_hammingNorm_of_isBinary`. -/
theorem sum_sq_real_eq_hammingNorm_of_isBinary {n : ℕ} {s : Fin n → ℤ}
    (hs : IsBinarySecret s) :
    ∑ i : Fin n, (s i : ℝ) ^ 2 = (hammingNorm s : ℝ) :=
  sum_sq_real_eq_hammingNorm_of_isTernary hs.isTernarySecret

/-! ### LWE samples and batches -/

/-- Cast an integer vector coordinatewise into `ZMod q`. -/
@[expose]
def intVecToZMod {n : ℕ} (q : ℕ) (v : Fin n → ℤ) : Fin n → ZMod q :=
  fun i ↦ (v i : ZMod q)

@[simp]
theorem intVecToZMod_apply {n : ℕ} (q : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    intVecToZMod q v i = (v i : ZMod q) := rfl

/-- Cast an integer matrix entrywise into `ZMod q`. -/
@[expose]
def intMatToZMod {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) (ZMod q) :=
  M.map (Int.castRingHom (ZMod q))

@[simp]
theorem intMatToZMod_apply {m n : ℕ} (q : ℕ) (M : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) : intMatToZMod q M i j = (M i j : ZMod q) := rfl

/-- A single LWE sample `(a, b) ∈ (ZMod q)^n × ZMod q` (`main.tex:141–142`). -/
@[ext]
structure LweSample (n q : ℕ) where
  /-- Public vector `a ∈ (ZMod q)^n`. -/
  a : Fin n → ZMod q
  /-- Noisy modular inner product `b ∈ ZMod q`. -/
  b : ZMod q

/-- An LWE sample `(a, b)` satisfies the LWE relation with secret `s` and integer error `e`
when `b = a · s + e` in `ZMod q` (`main.tex:142`). -/
def LweSample.Satisfies {n q : ℕ} (sample : LweSample n q)
    (s : Fin n → ℤ) (e : ℤ) : Prop :=
  sample.b = sample.a ⬝ᵥ intVecToZMod q s + (e : ZMod q)

/-- Characterization of `LweSample.Satisfies`. -/
theorem LweSample.satisfies_iff {n q : ℕ} (sample : LweSample n q)
    (s : Fin n → ℤ) (e : ℤ) :
    sample.Satisfies s e ↔ sample.b = sample.a ⬝ᵥ intVecToZMod q s + (e : ZMod q) := Iff.rfl

/-- A batch of `m` LWE samples `(A, b)` in dimension `n` modulo `q` (`main.tex:146`). -/
@[ext]
structure LweBatch (m n q : ℕ) where
  /-- Matrix `A` whose `m` rows are the LWE sample vectors `a_i`. -/
  A : Matrix (Fin m) (Fin n) (ZMod q)
  /-- Vector `b` of noisy modular inner products `b_i`. -/
  b : Fin m → ZMod q

/-- Extract the `i`-th sample from an `LweBatch`. -/
@[expose]
def LweBatch.sample {m n q : ℕ} (batch : LweBatch m n q) (i : Fin m) : LweSample n q :=
  ⟨batch.A i, batch.b i⟩

/-- A batch `(A, b)` satisfies the LWE relation with secret `s` and error vector `e` when
`b = A *ᵥ s + e` in `(ZMod q)^m` (`main.tex:146,236`). -/
def LweBatch.Satisfies {m n q : ℕ} (batch : LweBatch m n q)
    (s : Fin n → ℤ) (e : Fin m → ℤ) : Prop :=
  batch.b = batch.A *ᵥ intVecToZMod q s + intVecToZMod q e

/-- Characterization of `LweBatch.Satisfies`. -/
theorem LweBatch.satisfies_iff {m n q : ℕ} (batch : LweBatch m n q)
    (s : Fin n → ℤ) (e : Fin m → ℤ) :
    batch.Satisfies s e ↔
      batch.b = batch.A *ᵥ intVecToZMod q s + intVecToZMod q e := Iff.rfl

/-- A batch satisfies LWE iff every row sample satisfies LWE. -/
theorem LweBatch.satisfies_iff_forall_sample {m n q : ℕ} (batch : LweBatch m n q)
    (s : Fin n → ℤ) (e : Fin m → ℤ) :
    batch.Satisfies s e ↔ ∀ i : Fin m, (batch.sample i).Satisfies s (e i) := by
  constructor
  · intro h i
    have hi := congrFun h i
    simpa [LweBatch.sample, LweSample.Satisfies, Matrix.mulVec] using hi
  · intro h
    funext i
    simpa [LweBatch.sample, LweSample.Satisfies, Matrix.mulVec] using h i

/-- Bridge to upstream `Cslib.Crypto.LWE.publicMatrix`: when `batch.Satisfies s e`, augmenting
`batch.A` with `batch.b` as column `0` equals `Cslib.Crypto.LWE.publicMatrix`. -/
theorem LweBatch.publicMatrix_eq {m n q : ℕ} {batch : LweBatch m n q}
    {s : Fin n → ℤ} {e : Fin m → ℤ} (h : batch.Satisfies s e) :
    (fun i ↦ Fin.cons (batch.b i) (batch.A i)) =
      Cslib.Crypto.LWE.publicMatrix batch.A (intVecToZMod q s) (intVecToZMod q e) := by
  funext i j
  have hi := congrFun h i
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simpa [Cslib.Crypto.LWE.publicMatrix] using hi
  · simp [Cslib.Crypto.LWE.publicMatrix]

/-! ### Centered representatives and NoMod -/

/-- Centered integer inner product `a · s` computed without modular reduction from the centered
representatives `valMinAbs` of `a` (`main.tex:492`). -/
def centeredDot {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (s : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, (a i).valMinAbs * s i

/-- Explicit sum representation of `centeredDot`. -/
theorem centeredDot_eq_sum {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (s : Fin n → ℤ) :
    centeredDot q a s = ∑ i : Fin n, (a i).valMinAbs * s i := by rfl

/-- Centered non-modular residual `x = a · s - b` computed in `ℤ` from the centered
representatives of `a` and `b` (`main.tex:492–493`). -/
def noModResidual {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q) (s : Fin n → ℤ) : ℤ :=
  centeredDot q a s - b.valMinAbs

/-- Explicit subtraction representation of `noModResidual`. -/
theorem noModResidual_eq_sub {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q) (s : Fin n → ℤ) :
    noModResidual q a b s = centeredDot q a s - b.valMinAbs := by rfl

/-- Reduction modulo `q` of `centeredDot` recovers the modular inner product `a · s`. -/
@[simp]
theorem intCast_centeredDot {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (s : Fin n → ℤ) :
    (centeredDot q a s : ZMod q) = a ⬝ᵥ intVecToZMod q s := by
  simp [centeredDot, dotProduct, ZMod.coe_valMinAbs]

/-- Reduction modulo `q` of `noModResidual` recovers `a · s - b`. -/
@[simp]
theorem intCast_noModResidual {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q)
    (s : Fin n → ℤ) :
    (noModResidual q a b s : ZMod q) = a ⬝ᵥ intVecToZMod q s - b := by
  simp [noModResidual, ZMod.coe_valMinAbs]

/-- The `NoMod` predicate `|x| < q / 2` stated without rounding as `2 * |x| < q`
(`main.tex:493`). -/
def IsNoMod {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q) (s : Fin n → ℤ) : Prop :=
  2 * |noModResidual q a b s| < (q : ℤ)

/-- Integer characterization of `IsNoMod`. -/
theorem isNoMod_iff {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q) (s : Fin n → ℤ) :
    IsNoMod q a b s ↔ 2 * |noModResidual q a b s| < (q : ℤ) := Iff.rfl

/-- `IsNoMod` is decidable. -/
instance instDecidableIsNoMod {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q)
    (s : Fin n → ℤ) : Decidable (IsNoMod q a b s) :=
  inferInstanceAs (Decidable (2 * |noModResidual q a b s| < (q : ℤ)))

/-- Equivalence between `IsNoMod` and the real inequality `|x| < q / 2` (`main.tex:493`). -/
theorem isNoMod_iff_abs_lt_half {n : ℕ} (q : ℕ) (a : Fin n → ZMod q) (b : ZMod q)
    (s : Fin n → ℤ) :
    IsNoMod q a b s ↔ |(noModResidual q a b s : ℝ)| < (q : ℝ) / 2 := by
  unfold IsNoMod
  constructor
  · intro h
    have hr : (2 : ℝ) * |(noModResidual q a b s : ℝ)| < (q : ℝ) := by
      exact_mod_cast h
    linarith
  · intro h
    have hr : (2 : ℝ) * |(noModResidual q a b s : ℝ)| < (q : ℝ) := by linarith
    exact_mod_cast hr

/-- The `NoMod` fraction of a dataset of `N` LWE samples for a secret `s` (`main.tex:494`). -/
noncomputable def noModFraction {N n : ℕ} (q : ℕ) (samples : Fin N → LweSample n q)
    (s : Fin n → ℤ) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ IsNoMod q (samples i).a (samples i).b s).card : ℝ) / N

/-- The `NoMod` fraction lies in `[0, 1]`. -/
theorem noModFraction_mem_Icc {N n : ℕ} (q : ℕ) (samples : Fin N → LweSample n q)
    (s : Fin n → ℤ) :
    noModFraction q samples s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold noModFraction
  constructor
  · positivity
  · by_cases hN : N = 0
    · subst hN; simp
    · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [div_le_one hpos]
      have hle :
          (Finset.univ.filter fun i : Fin N ↦ IsNoMod q (samples i).a (samples i).b s).card ≤ N :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast hle

end Papers.arxiv_2306_11641
