module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, R. B. Bapat, and Mohammad Farrokhi
Derakhshandeh Ghouchan, "Moore-Penrose inverses of incidence matrices", arXiv:2305.12929 (v1),
https://arxiv.org/abs/2305.12929v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.InclusionMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Group.ForwardDiff

/-!
# Set Inclusion Incidence Matrices and Candidate Moore–Penrose Inverses

This module formalizes the definitions, Ruiz's alternating binomial identity (Proposition 2.1),
diagonal identities, and slice-intersection counting formulas from Section 2 ("Set inclusion
incidence matrices", lines 84–121) of A. Azimi, R. B. Bapat, and M. Farrokhi D. G., *Moore-Penrose
inverses of incidence matrices*, `arXiv:2305.12929v1`, under standard Lean axioms. The one-sided
inverse identities, symmetry, Moore–Penrose pseudoinverse formulas, prime-characteristic criteria,
and concrete benchmarks are developed downstream in
`Papers.arxiv_2305_12929.SetInclusionMoorePenrose`.

Given a finite ground type `α` of cardinality `n` and integers `0 ≤ r ≤ c`, the set inclusion
incidence matrix `M = setInclusionMatrix R α r c` wraps the canonical `PaperLib` carrier
`Finset.inclusionMatrix α R r c`, with rows indexed by `Johnson.Slice α r`, columns indexed by
`Johnson.Slice α c`, and `(R, C)`-entry equal to `1` if `R ⊆ C` and `0` otherwise. With
`N = max n (r + c)` and `i = #(R ∩ C)`, the candidate matrix `M* = setInclusionCandidate K α r c`
has `(C, R)`-entry
$$M^*_{C, R} = (-1)^{r - i}
  \frac{\binom{c - i - 1}{r - i}}{\binom{N - r}{c - r}\binom{N - c}{r - i}},$$
where the numerator binomial coefficient is evaluated via `Ring.choose` on `ℤ` so that the diagonal
case `r = c`, `i = c` evaluates `Ring.choose (-1 : ℤ) 0 = 1` without truncated natural subtraction.

## Main declarations

- `sum_neg_one_pow_mul_choose_mul_eval_eq_zero`,
  `sum_neg_one_pow_mul_choose_mul_eval_eq_zero_of_natDegree_lt`,
  `sum_neg_one_pow_mul_choose_mul_eval_real_eq_zero`: Ruiz's alternating binomial identity
  $\sum_{i=0}^n (-1)^i \binom{n}{i} p(i) = 0$ for polynomials of degree `< n` (Proposition 2.1).
- `setInclusionMatrix`, `setInclusionMatrix_eq_finsetInclusionMatrix`, `setInclusionMatrix_def`,
  `setInclusionMatrix_apply`, `setInclusionMatrix_apply_of_subset`,
  `setInclusionMatrix_apply_of_not_subset`, `map_setInclusionMatrix`, `setInclusionMatrixFin`,
  `setInclusionMatrixFin_def`, `setInclusionMatrixFin_apply`,
  `setInclusionMatrixFin_apply_of_subset`, `setInclusionMatrixFin_apply_of_not_subset`: set
  inclusion incidence matrix $M(n; r, c)$ defined via `Finset.inclusionMatrix`.
- `setInclusionCandidate`, `setInclusionCandidate_def`, `setInclusionCandidate_apply`,
  `setInclusionCandidateFin`, `setInclusionCandidateFin_def`, `setInclusionCandidateFin_apply`,
  `setInclusionCandidate_denom_pos`: candidate Moore–Penrose inverse $M^*$ and positivity of its
  binomial denominator.
- `setInclusionMatrix_self_eq_one`, `setInclusionCandidate_self_eq_one`,
  `card_slice_superset_inter_eq_aux`, `card_slice_superset_inter_eq`,
  `card_slice_subset_inter_eq`: diagonal (`r = c`) identities and subset slice intersection
  counting formulas for upward `c`-slices and downward `r`-slices.

## Source correspondence

From `main.tex` (`arXiv:2305.12929v1`), Section 2 (lines 84–121):

- Lines 85–87 (definitions of $M = M(n; r, c)$ and $M^*$): `setInclusionMatrix`,
  `setInclusionMatrix_eq_finsetInclusionMatrix`, `setInclusionMatrixFin`, `setInclusionCandidate`,
  `setInclusionCandidateFin`, `setInclusionCandidate_denom_pos`.
- Proposition 2.1 (, lines 89–92):
  `sum_neg_one_pow_mul_choose_mul_eval_eq_zero`,
  `sum_neg_one_pow_mul_choose_mul_eval_eq_zero_of_natDegree_lt`,
  `sum_neg_one_pow_mul_choose_mul_eval_real_eq_zero`.
- Lemma 2.2 (, lines 94–121, counting and
  diagonal preliminaries): `setInclusionMatrix_self_eq_one`, `setInclusionCandidate_self_eq_one`,
  `card_slice_superset_inter_eq_aux`, `card_slice_superset_inter_eq`,
  `card_slice_subset_inter_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12929

open Finset

/-! ### Ruiz's alternating binomial identity (Proposition 2.1) -/

section RuizIdentity

/-- **Ruiz's identity.** Over any commutative ring `R`, if `p : Polynomial R` has degree strictly
less than `n : ℕ` (including `p = 0` when `n = 0`), then
`∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (n.choose i : R) * p.eval (i : R) = 0`. -/
theorem sum_neg_one_pow_mul_choose_mul_eval_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {p : Polynomial R} (hp : p.degree < (n : WithBot ℕ)) :
    ∑ i ∈ range (n + 1), (-1 : R) ^ i * (n.choose i : R) * p.eval (i : R) = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hnd : p.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    have hdiff : (fwdDiff (1 : R))^[n] p.eval (0 : R) = 0 :=
      congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hnd) 0
    have hmul : (-1 : R) ^ n * ((fwdDiff (1 : R))^[n] p.eval (0 : R)) = 0 := by
      rw [hdiff, mul_zero]
    rw [fwdDiff_iter_eq_sum_shift, mul_sum] at hmul
    refine Eq.trans ?_ hmul
    refine sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [zero_add, nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    have hsign : (-1 : R) ^ n * (-1 : R) ^ (n - i) = (-1 : R) ^ i := by
      calc (-1 : R) ^ n * (-1 : R) ^ (n - i)
          = (-1 : R) ^ (n - i + i) * (-1 : R) ^ (n - i) := by rw [Nat.sub_add_cancel hin]
        _ = ((-1 : R) * (-1 : R)) ^ (n - i) * (-1 : R) ^ i := by rw [pow_add, mul_pow]; ring
        _ = (-1 : R) ^ i := by simp
    calc (-1 : R) ^ i * (n.choose i : R) * p.eval (i : R)
        = ((-1 : R) ^ n * (-1 : R) ^ (n - i)) * (n.choose i : R) * p.eval (i : R) := by
            rw [hsign]
      _ = (-1 : R) ^ n * (((-1 : R) ^ (n - i) * (n.choose i : R)) * p.eval (i : R)) := by ring

/-- `natDegree` formulation of Ruiz's identity: if `p.natDegree < n`, then
`∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (n.choose i : R) * p.eval (i : R) = 0`. -/
theorem sum_neg_one_pow_mul_choose_mul_eval_eq_zero_of_natDegree_lt {R : Type*} [CommRing R]
    {n : ℕ} {p : Polynomial R} (hp : p.natDegree < n) :
    ∑ i ∈ range (n + 1), (-1 : R) ^ i * (n.choose i : R) * p.eval (i : R) = 0 := by
  refine sum_neg_one_pow_mul_choose_mul_eval_eq_zero ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Polynomial.degree_eq_natDegree hp0]
    exact WithBot.coe_lt_coe.mpr hp

/-- Real specialization of Ruiz's identity for `p : Polynomial ℝ` of degree `< n`. -/
theorem sum_neg_one_pow_mul_choose_mul_eval_real_eq_zero {n : ℕ} {p : Polynomial ℝ}
    (hp : p.degree < (n : WithBot ℕ)) :
    ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * p.eval (i : ℝ) = 0 :=
  sum_neg_one_pow_mul_choose_mul_eval_eq_zero hp

end RuizIdentity

/-! ### Set inclusion incidence matrix and candidate Moore–Penrose inverse -/

section MatrixDefs

/-- The set inclusion incidence matrix indexed by `r`-element subsets and `c`-element subsets of
`α`, defined via `Finset.inclusionMatrix` with `(A, B)`-entry `1` when `A.1 ⊆ B.1` and `0`
otherwise. -/
noncomputable def setInclusionMatrix (R α : Type*) [Zero R] [One R] (r c : ℕ) :
    Matrix (Johnson.Slice α r) (Johnson.Slice α c) R := by
  classical
  exact Finset.inclusionMatrix α R r c

/-- Agreement of `setInclusionMatrix` with the canonical `Finset.inclusionMatrix` when
`[DecidableEq α]` is available. -/
@[simp, grind =]
theorem setInclusionMatrix_eq_finsetInclusionMatrix (R α : Type*) [Zero R] [One R] [DecidableEq α]
    (r c : ℕ) :
    setInclusionMatrix R α r c = Finset.inclusionMatrix α R r c := by
  dsimp only [setInclusionMatrix]
  congr
  funext a b
  exact Subsingleton.elim _ _

/-- Definitional unfolding of `setInclusionMatrix`. -/
theorem setInclusionMatrix_def (R α : Type*) [Zero R] [One R] (r c : ℕ) :
    setInclusionMatrix R α r c =
      Matrix.of fun A B ↦ @ite R (A.1 ⊆ B.1) (Classical.propDecidable _) 1 0 := by
  classical
  rw [setInclusionMatrix_eq_finsetInclusionMatrix, Finset.inclusionMatrix_def]
  ext A B
  simp only [Matrix.of_apply]
  congr

/-- Entry formula for `setInclusionMatrix` under any `Decidable (A.1 ⊆ B.1)` instance. -/
theorem setInclusionMatrix_apply {R α : Type*} [Zero R] [One R] {r c : ℕ}
    (A : Johnson.Slice α r) (B : Johnson.Slice α c) [Decidable (A.1 ⊆ B.1)] :
    setInclusionMatrix R α r c A B = if A.1 ⊆ B.1 then 1 else 0 := by
  rw [setInclusionMatrix_def, Matrix.of_apply]
  congr

/-- Entry of `setInclusionMatrix` when `A.1 ⊆ B.1`. -/
@[simp, grind =]
theorem setInclusionMatrix_apply_of_subset {R α : Type*} [Zero R] [One R] {r c : ℕ}
    {A : Johnson.Slice α r} {B : Johnson.Slice α c} (h : A.1 ⊆ B.1) :
    setInclusionMatrix R α r c A B = 1 := by
  classical
  simp [setInclusionMatrix_apply, h]

/-- Entry of `setInclusionMatrix` when `¬ A.1 ⊆ B.1`. -/
@[simp, grind =]
theorem setInclusionMatrix_apply_of_not_subset {R α : Type*} [Zero R] [One R] {r c : ℕ}
    {A : Johnson.Slice α r} {B : Johnson.Slice α c} (h : ¬ A.1 ⊆ B.1) :
    setInclusionMatrix R α r c A B = 0 := by
  classical
  simp [setInclusionMatrix_apply, h]

/-- Mapping a zero- and one-preserving function across `setInclusionMatrix` yields
`setInclusionMatrix` over the target carrier. -/
theorem map_setInclusionMatrix {R S α : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (r c : ℕ) :
    (setInclusionMatrix R α r c).map f = setInclusionMatrix S α r c := by
  ext A B
  by_cases h : A.1 ⊆ B.1 <;> simp [h, hf0, hf1]

/-- Set inclusion incidence matrix $M(n; r, c)$ on the canonical `n`-element ground set `Fin n`. -/
noncomputable def setInclusionMatrixFin (R : Type*) [Zero R] [One R] (n r c : ℕ) :
    Matrix (Johnson.Slice (Fin n) r) (Johnson.Slice (Fin n) c) R :=
  setInclusionMatrix R (Fin n) r c

/-- Definitional unfolding of `setInclusionMatrixFin`. -/
theorem setInclusionMatrixFin_def (R : Type*) [Zero R] [One R] (n r c : ℕ) :
    setInclusionMatrixFin R n r c = setInclusionMatrix R (Fin n) r c := by
  unfold setInclusionMatrixFin
  rfl

/-- Entry formula for `setInclusionMatrixFin`. -/
theorem setInclusionMatrixFin_apply {R : Type*} [Zero R] [One R] {n r c : ℕ}
    (A : Johnson.Slice (Fin n) r) (B : Johnson.Slice (Fin n) c) :
    setInclusionMatrixFin R n r c A B = if A.1 ⊆ B.1 then 1 else 0 :=
  setInclusionMatrix_apply A B

/-- Entry of `setInclusionMatrixFin` when `A.1 ⊆ B.1`. -/
@[simp, grind =]
theorem setInclusionMatrixFin_apply_of_subset {R : Type*} [Zero R] [One R] {n r c : ℕ}
    {A : Johnson.Slice (Fin n) r} {B : Johnson.Slice (Fin n) c} (h : A.1 ⊆ B.1) :
    setInclusionMatrixFin R n r c A B = 1 :=
  setInclusionMatrix_apply_of_subset h

/-- Entry of `setInclusionMatrixFin` when `¬ A.1 ⊆ B.1`. -/
@[simp, grind =]
theorem setInclusionMatrixFin_apply_of_not_subset {R : Type*} [Zero R] [One R] {n r c : ℕ}
    {A : Johnson.Slice (Fin n) r} {B : Johnson.Slice (Fin n) c} (h : ¬ A.1 ⊆ B.1) :
    setInclusionMatrixFin R n r c A B = 0 :=
  setInclusionMatrix_apply_of_not_subset h

/-- Candidate Moore–Penrose inverse $M^*$ of `setInclusionMatrix K α r c`, indexed by
`Johnson.Slice α c` and `Johnson.Slice α r`, with `(C, R)`-entry
`(-1)^(r - i) * Ring.choose (c - i - 1) (r - i) / ((N - r).choose (c - r) * (N - c).choose (r - i))`
where `N = max (Fintype.card α) (r + c)` and `i = #(R.1 ∩ C.1)`. -/
noncomputable def setInclusionCandidate (K α : Type*) [Field K] [Fintype α] (r c : ℕ) :
    Matrix (Johnson.Slice α c) (Johnson.Slice α r) K :=
  Matrix.of fun C R ↦
    let N := max (Fintype.card α) (r + c)
    let i := by classical exact #(R.1 ∩ C.1)
    (-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
      (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K))

/-- Definitional unfolding of `setInclusionCandidate`. -/
theorem setInclusionCandidate_def (K α : Type*) [Field K] [Fintype α] (r c : ℕ) :
    setInclusionCandidate K α r c =
      Matrix.of fun C R ↦
        let N := max (Fintype.card α) (r + c)
        let i := by classical exact #(R.1 ∩ C.1)
        (-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
          (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)) := by
  unfold setInclusionCandidate
  rfl

/-- Entry evaluation of `setInclusionCandidate` when `[DecidableEq α]` is available. -/
@[simp, grind =]
theorem setInclusionCandidate_apply {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    {r c : ℕ} (C : Johnson.Slice α c) (R : Johnson.Slice α r) :
    setInclusionCandidate K α r c C R =
      let N := max (Fintype.card α) (r + c)
      let i := #(R.1 ∩ C.1)
      (-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
        (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)) := by
  rw [setInclusionCandidate_def, Matrix.of_apply]
  dsimp only
  convert rfl

/-- Candidate Moore–Penrose inverse $M^*$ on `Fin n`. -/
noncomputable def setInclusionCandidateFin (K : Type*) [Field K] (n r c : ℕ) :
    Matrix (Johnson.Slice (Fin n) c) (Johnson.Slice (Fin n) r) K :=
  setInclusionCandidate K (Fin n) r c

/-- Definitional unfolding of `setInclusionCandidateFin`. -/
theorem setInclusionCandidateFin_def (K : Type*) [Field K] (n r c : ℕ) :
    setInclusionCandidateFin K n r c = setInclusionCandidate K (Fin n) r c := by
  unfold setInclusionCandidateFin
  rfl

/-- Entry evaluation of `setInclusionCandidateFin`. -/
@[simp, grind =]
theorem setInclusionCandidateFin_apply {K : Type*} [Field K] {n r c : ℕ}
    (C : Johnson.Slice (Fin n) c) (R : Johnson.Slice (Fin n) r) :
    setInclusionCandidateFin K n r c C R =
      let N := max n (r + c)
      let i := #(R.1 ∩ C.1)
      (-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
        (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)) := by
  rw [setInclusionCandidateFin_def, setInclusionCandidate_apply, Fintype.card_fin]

/-- Strict positivity of the binomial denominator `(N - r).choose (c - r) * (N - c).choose (r - i)`
appearing in `setInclusionCandidate`, where `N = max (Fintype.card α) (r + c)`. -/
theorem setInclusionCandidate_denom_pos (α : Type*) [Fintype α] (r c i : ℕ) :
    let N := max (Fintype.card α) (r + c)
    0 < (N - r).choose (c - r) * (N - c).choose (r - i) := by
  dsimp only
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

end MatrixDefs

/-! ### Diagonal case `r = c` and subset slice intersection counting lemmas -/

section CountingAndDiagonal

/-- On the diagonal `r = c`, `setInclusionMatrix R α r r` equals the identity matrix `1`. -/
theorem setInclusionMatrix_self_eq_one (R α : Type*) [Zero R] [One R] [DecidableEq α] (r : ℕ) :
    setInclusionMatrix R α r r = 1 := by
  rw [setInclusionMatrix_eq_finsetInclusionMatrix, Finset.inclusionMatrix_self]

/-- On the diagonal `r = c`, `setInclusionCandidate K α r r` equals the identity matrix `1`. -/
theorem setInclusionCandidate_self_eq_one (K α : Type*) [Field K] [Fintype α] [DecidableEq α]
    (r : ℕ) :
    setInclusionCandidate K α r r = 1 := by
  ext C R
  rw [setInclusionCandidate_apply]
  dsimp only
  by_cases hCR : C = R
  · subst hCR; simp [C.2]
  · have hlt : #(R.1 ∩ C.1) < r := by
      refine lt_of_le_of_ne ((card_le_card inter_subset_left).trans_eq R.2) fun heq ↦ hCR ?_
      have hEq : R.1 ∩ C.1 = R.1 :=
        eq_of_subset_of_card_le inter_subset_left (R.2.trans_le heq.symm.le)
      have hsub : R.1 ⊆ C.1 := hEq ▸ inter_subset_right
      exact Subtype.ext (eq_of_subset_of_card_le hsub (by rw [C.2, R.2])).symm
    have hcast : (r : ℤ) - (#(R.1 ∩ C.1) : ℤ) - 1 = ((r - 1 - #(R.1 ∩ C.1) : ℕ) : ℤ) := by omega
    rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp [hCR]

private lemma superset_decomp {α : Type*} [DecidableEq α] {C R R' : Finset α} (hRC : R ⊆ C) :
    R ∪ (C ∩ (R' \ R)) ∪ (C \ (R ∪ R')) = C := by
  ext x
  simp only [mem_union, mem_inter, mem_sdiff]
  by_cases hxR : x ∈ R <;> by_cases hxR' : x ∈ R' <;> simp [hxR, hxR', @hRC x]

/-- Unconstrained counting formula for the number of `c`-element subsets `C ⊇ R.1` satisfying
`#(C.1 ∩ R'.1) = i` for fixed `r`-element subsets `R, R'` with `k = #(R.1 ∩ R'.1)`. -/
theorem card_slice_superset_inter_eq_aux {α : Type*} [Fintype α] [DecidableEq α]
    {r c : ℕ} (R R' : Johnson.Slice α r) (i : ℕ) :
    #(univ.filter fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1 ∧ #(C.1 ∩ R'.1) = i) =
      let k := #(R.1 ∩ R'.1)
      if k ≤ i ∧ r + i ≤ c + k then
        (r - k).choose (i - k) * (Fintype.card α - (2 * r - k)).choose (c + k - (r + i))
      else 0 := by
  dsimp only
  set k := #(R.1 ∩ R'.1)
  have hk_le_r : k ≤ r := (card_le_card inter_subset_left).trans_eq R.2
  split_ifs with hcond
  · rcases hcond with ⟨hki, hric⟩
    let U₁ : Finset α := R'.1 \ R.1
    let U₂ : Finset α := univ \ (R.1 ∪ R'.1)
    have hbij : #(univ.filter fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1 ∧ #(C.1 ∩ R'.1) = i) =
        #((U₁.powersetCard (i - k)) ×ˢ (U₂.powersetCard (c + k - (r + i)))) := by
      refine card_bij (fun C _ ↦ (C.1 ∩ U₁, C.1 \ (R.1 ∪ R'.1))) ?_ ?_ ?_
      · intro C hC
        rcases (mem_filter.mp hC).2 with ⟨hRC, hCi⟩
        have hdisj1 : Disjoint (R.1 ∩ R'.1) (C.1 ∩ U₁) :=
          disjoint_left.mpr fun _ hx1 hx2 ↦
            (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).1
        have hunion1 : (R.1 ∩ R'.1) ∪ (C.1 ∩ U₁) = C.1 ∩ R'.1 := by
          ext x; simp only [U₁, mem_union, mem_inter, mem_sdiff]
          by_cases hxR : x ∈ R.1 <;> simp [hxR, @hRC x]
        have hcard1 : #(C.1 ∩ U₁) = i - k := by
          have hc1 := card_union_of_disjoint hdisj1
          rw [hunion1, hCi] at hc1; change i = k + #(C.1 ∩ U₁) at hc1; omega
        have hdisjR1 : Disjoint R.1 (C.1 ∩ U₁) :=
          disjoint_left.mpr fun _ hxR hxU ↦ (mem_sdiff.mp (mem_inter.mp hxU).2).2 hxR
        have hdisj2 : Disjoint (R.1 ∪ (C.1 ∩ U₁)) (C.1 \ (R.1 ∪ R'.1)) :=
          disjoint_left.mpr fun _ hx1 hx2 ↦ (mem_sdiff.mp hx2).2 <| (mem_union.mp hx1).elim
            (mem_union_left _) fun hxU ↦ mem_union_right _ (mem_sdiff.mp (mem_inter.mp hxU).2).1
        have hcard2 : #(C.1 \ (R.1 ∪ R'.1)) = c + k - (r + i) := by
          have hc2 : #(R.1 ∪ (C.1 ∩ U₁) ∪ (C.1 \ (R.1 ∪ R'.1))) = c := by
            rw [superset_decomp hRC, C.2]
          rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisjR1, R.2, hcard1] at hc2
          omega
        simp only [U₂, mem_product, mem_powersetCard]
        exact ⟨⟨inter_subset_right, hcard1⟩,
          ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩, hcard2⟩⟩
      · intro C₁ hC₁ C₂ hC₂ heq
        injection heq with heq1 heq2
        exact Subtype.ext (by
          rw [← superset_decomp (mem_filter.mp hC₁).2.1,
            ← superset_decomp (mem_filter.mp hC₂).2.1, heq1, heq2])
      · rintro ⟨S₁, S₂⟩ hS
        simp only [mem_product, mem_powersetCard] at hS
        rcases hS with ⟨⟨hS₁U, hS₁c⟩, ⟨hS₂U, hS₂c⟩⟩
        have hd1 : Disjoint R.1 S₁ :=
          disjoint_left.mpr fun _ hxR hxS₁ ↦ (mem_sdiff.mp (hS₁U hxS₁)).2 hxR
        have hd2 : Disjoint (R.1 ∪ S₁) S₂ :=
          disjoint_left.mpr fun _ hx1 hxS₂ ↦ (mem_sdiff.mp (hS₂U hxS₂)).2 <|
            (mem_union.mp hx1).elim (mem_union_left _) fun hxS₁ ↦
              mem_union_right _ (mem_sdiff.mp (hS₁U hxS₁)).1
        have hcardC : #(R.1 ∪ S₁ ∪ S₂) = c := by
          rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, R.2, hS₁c, hS₂c]; omega
        refine ⟨⟨R.1 ∪ S₁ ∪ S₂, hcardC⟩, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨subset_union_left.trans subset_union_left, ?_⟩
          have hinter : (R.1 ∪ S₁ ∪ S₂) ∩ R'.1 = (R.1 ∩ R'.1) ∪ S₁ := by
            ext x; simp only [mem_inter, mem_union]
            exact ⟨fun ⟨hu, hxR'⟩ ↦ hu.elim (fun h1 ↦ h1.elim (fun hxR ↦ Or.inl ⟨hxR, hxR'⟩)
              Or.inr) fun hxS₂ ↦ False.elim ((mem_sdiff.mp (hS₂U hxS₂)).2 (mem_union_right _ hxR')),
              fun h ↦ h.elim (fun ⟨hxR, hxR'⟩ ↦ ⟨Or.inl (Or.inl hxR), hxR'⟩)
                fun hxS₁ ↦ ⟨Or.inl (Or.inr hxS₁), (mem_sdiff.mp (hS₁U hxS₁)).1⟩⟩
          rw [hinter, card_union_of_disjoint (hd1.mono_left inter_subset_left), hS₁c]
          change k + (i - k) = i; omega
        · refine Prod.ext ?_ ?_
          · ext x; simp only [U₁, mem_inter, mem_union, mem_sdiff]
            exact ⟨fun ⟨hu, hxR', hnotR⟩ ↦ hu.elim (fun h1 ↦ h1.elim (False.elim ∘ hnotR) id)
              fun hxS₂ ↦ False.elim ((mem_sdiff.mp (hS₂U hxS₂)).2 (mem_union_right _ hxR')),
              fun hxS₁ ↦ let h := mem_sdiff.mp (hS₁U hxS₁); ⟨Or.inl (Or.inr hxS₁), h.1, h.2⟩⟩
          · ext x; simp only [mem_sdiff, mem_union, not_or]
            exact ⟨fun ⟨hu, hnotR, hnotR'⟩ ↦ hu.elim (fun h1 ↦ h1.elim (False.elim ∘ hnotR)
              fun hxS₁ ↦ False.elim (hnotR' (mem_sdiff.mp (hS₁U hxS₁)).1)) id,
              fun hxS₂ ↦
                let h := not_or.mp (mt mem_union.mpr (mem_sdiff.mp (hS₂U hxS₂)).2)
                ⟨Or.inr hxS₂, h.1, h.2⟩⟩
    have hcardU₁ : #U₁ = r - k := by dsimp only [U₁]; rw [card_sdiff, R'.2]
    have hcardU₂ : #U₂ = Fintype.card α - (2 * r - k) := by
      dsimp only [U₂]; rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have hu := card_union_add_card_inter R.1 R'.1
      rw [R.2, R'.2] at hu; change #(R.1 ∪ R'.1) + k = r + r at hu; congr 1; omega
    rw [hbij, card_product, card_powersetCard, card_powersetCard, hcardU₁, hcardU₂]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro C _ ⟨hRC, hCi⟩
    apply hcond
    have hki : k ≤ i := hCi ▸ card_le_card (inter_subset_inter_right hRC)
    have hcu := card_union_add_card_inter R.1 (C.1 ∩ R'.1)
    have hinter : R.1 ∩ (C.1 ∩ R'.1) = R.1 ∩ R'.1 := by
      ext x; simp only [mem_inter]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hRC h.1, h.2⟩⟩
    rw [hinter, R.2, hCi] at hcu
    have hleC : #(R.1 ∪ (C.1 ∩ R'.1)) ≤ c :=
      (card_le_card (union_subset hRC inter_subset_left)).trans_eq C.2
    change #(R.1 ∪ (C.1 ∩ R'.1)) + k = r + i at hcu
    exact ⟨hki, by omega⟩

/-- For `r`-element subsets `R, R'` of `α` with `k = #(R.1 ∩ R'.1)`, `r ≤ c`, and
`r + c ≤ Fintype.card α`, the number of `c`-element subsets `C ⊇ R.1` satisfying
`#(C.1 ∩ R'.1) = i` (`k ≤ i`) equals
`(r - k).choose (i - k) * (Fintype.card α - 2 * r + k).choose (c + k - (r + i))` when
`r + i ≤ c + k`, and `0` otherwise. -/
theorem card_slice_superset_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    {r c i : ℕ} (hrc : r ≤ c) (hrcn : r + c ≤ Fintype.card α)
    (R R' : Johnson.Slice α r) (hki : #(R.1 ∩ R'.1) ≤ i) :
    #(univ.filter fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1 ∧ #(C.1 ∩ R'.1) = i) =
      let k := #(R.1 ∩ R'.1)
      if r + i ≤ c + k then
        (r - k).choose (i - k) * (Fintype.card α - 2 * r + k).choose (c + k - (r + i))
      else 0 := by
  rw [card_slice_superset_inter_eq_aux R R' i]
  dsimp only
  have hk_le_r : #(R.1 ∩ R'.1) ≤ r := (card_le_card inter_subset_left).trans_eq R.2
  have hsub : Fintype.card α - (2 * r - #(R.1 ∩ R'.1)) = Fintype.card α - 2 * r + #(R.1 ∩ R'.1) :=
    by omega
  by_cases hric : r + i ≤ c + #(R.1 ∩ R'.1) <;> simp [hki, hric, hsub]

/-- For `c`-element subsets `C, C'` of `α` with `k = #(C.1 ∩ C'.1)` and `i ≤ r`, the number of
`r`-element subsets `R ⊆ C'.1` satisfying `#(R.1 ∩ C.1) = i` equals
`k.choose i * (c - k).choose (r - i)`. -/
theorem card_slice_subset_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    {r c i : ℕ} (hir : i ≤ r) (C C' : Johnson.Slice α c) :
    #(univ.filter fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1 ∧ #(R.1 ∩ C.1) = i) =
      (#(C.1 ∩ C'.1)).choose i * (c - #(C.1 ∩ C'.1)).choose (r - i) := by
  let U₁ : Finset α := C.1 ∩ C'.1
  let U₂ : Finset α := C'.1 \ C.1
  have hbij : #(univ.filter fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1 ∧ #(R.1 ∩ C.1) = i) =
      #((U₁.powersetCard i) ×ˢ (U₂.powersetCard (r - i))) := by
    refine card_bij (fun R _ ↦ (R.1 ∩ C.1, R.1 \ C.1)) ?_ ?_ ?_
    · intro R hR
      rcases (mem_filter.mp hR).2 with ⟨hRC', hRi⟩
      have hsub1 : R.1 ∩ C.1 ⊆ U₁ := fun _ hx ↦
        mem_inter.mpr ⟨(mem_inter.mp hx).2, hRC' (mem_inter.mp hx).1⟩
      have hsub2 : R.1 \ C.1 ⊆ U₂ := sdiff_subset_sdiff hRC' (Subset.refl _)
      have hcard2 : #(R.1 \ C.1) = r - i := by rw [card_sdiff, R.2, inter_comm, hRi]
      simp only [mem_product, mem_powersetCard]
      exact ⟨⟨hsub1, hRi⟩, ⟨hsub2, hcard2⟩⟩
    · intro R₁ _ R₂ _ heq
      injection heq with heq1 heq2
      exact Subtype.ext (by
        rw [← sdiff_union_inter R₁.1 C.1, ← sdiff_union_inter R₂.1 C.1, heq1, heq2])
    · rintro ⟨S₁, S₂⟩ hS
      simp only [mem_product, mem_powersetCard] at hS
      rcases hS with ⟨⟨hS₁, hS₁c⟩, ⟨hS₂, hS₂c⟩⟩
      have hd : Disjoint S₁ S₂ :=
        disjoint_left.mpr fun _ hx1 hx2 ↦ (mem_sdiff.mp (hS₂ hx2)).2 (mem_inter.mp (hS₁ hx1)).1
      have hcardR : #(S₁ ∪ S₂) = r := by rw [card_union_of_disjoint hd, hS₁c, hS₂c]; omega
      have hinter : (S₁ ∪ S₂) ∩ C.1 = S₁ := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hu, hxC⟩ ↦ hu.elim id fun hxS₂ ↦
          False.elim ((mem_sdiff.mp (hS₂ hxS₂)).2 hxC),
          fun hxS₁ ↦ ⟨Or.inl hxS₁, (mem_inter.mp (hS₁ hxS₁)).1⟩⟩
      refine ⟨⟨S₁ ∪ S₂, hcardR⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact ⟨union_subset (hS₁.trans inter_subset_right) (hS₂.trans sdiff_subset),
          by rw [hinter, hS₁c]⟩
      · refine Prod.ext hinter ?_
        ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨hu, hxnotC⟩ ↦ hu.elim
          (fun hxS₁ ↦ False.elim (hxnotC (mem_inter.mp (hS₁ hxS₁)).1)) id,
          fun hxS₂ ↦ ⟨Or.inr hxS₂, (mem_sdiff.mp (hS₂ hxS₂)).2⟩⟩
  have hcardU₂ : #U₂ = c - #(C.1 ∩ C'.1) := by dsimp only [U₂]; rw [card_sdiff, C'.2]
  rw [hbij, card_product, card_powersetCard, card_powersetCard, hcardU₂]

end CountingAndDiagonal

end Papers.arxiv_2305_12929
