module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.OrthogonalInvariant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2308_03857.ReplacementMatrix
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Characteristic Polynomial, Spectral Gap, and Principal Eigenvector of the Replacement Matrix

This module formalizes the complete spectral analysis of the `(mk) × (mk)` replacement matrix `A`
and its transpose `Aᵀ` from Bhutani, Kalpathy, and Mahmoud (`arXiv:2308.03857v1`, Sections 3.1--3.2
and Section 4, Footnote 1) under standard Lean axioms:

1. **Characteristic polynomial and eigenvalues**:
   Over any commutative ring `R` with `0 < m` and `0 < k`, block similarity reduces `A` to an
   `m`-block upper-triangular matrix whose diagonal blocks are `H'ₖ - Iₖ` and `-r Iₖ`
   (`2 ≤ r ≤ m`), yielding
   `χ_A(X) = χ_{Aᵀ}(X) = (X - θ) (X + 1)^{k-1} ∏_{r=2}^m (X + r)^k`
   with `θ = balanceFactor mult m = m τ₀ - m - 1`.
2. **Determinant, Footnote 1 invertibility, and zero-sum spectral gap**:
   Over any characteristic-zero field `F` with `0 < m`, `0 < k`, and `2 ≤ τ₀`, `Aᵀ` is invertible
   if and only if `¬(m = 1 ∧ τ₀ = 2)`. On the zero-sum hyperplane orthogonal to the all-ones right
   eigenvector of `A`, `Aᵀ` has characteristic polynomial `(X + 1)^{k-1} ∏_{r=2}^m (X + r)^k`, so
   every complex eigenvalue on the zero-sum subspace satisfies `Re(z) ≤ -1 < θ / 2` whenever
   `0 < θ` (verifying the small-index Pólya urn condition `Re(λ₂) < (1 / 2) λ₁`).
3. **Principal eigenvector**:
   Closed-form construction of the `ℓ¹`-normalized principal eigenvector `v₁` via real falling
   factorials `(x)_r`, proof of strict positivity of all denominators, block recurrence, exact
   normalization `∑ v₁ = 1` (by Chu--Vandermonde telescoping), eigenvector equation
   `Aᵀ v₁ = θ v₁`, componentwise nonnegativity, and the exact nondegeneracy equivalence
   `(∀ p, 0 < v₁ p) ↔ 1 < mult i`.

## Main declarations

* `Papers.arxiv_2308_03857.charpoly_blockHPrime_sub_one`,
  `charpoly_replacementMatrix_range`, `charpoly_replacementMatrix`,
  `charpoly_replacementMatrix_transpose`: characteristic polynomials of `H'ₖ - Iₖ`, `A`, and `Aᵀ`.
* `Papers.arxiv_2308_03857.det_replacementMatrix_transpose`,
  `balanceFactor_eq_zero_iff`, `isUnit_det_replacementMatrix_transpose_iff`,
  `balanceFactor_pos_of_ne`: determinant formula and Footnote 1 invertibility criterion.
* `Papers.arxiv_2308_03857.zeroSumSubmodule`, `charpoly_restrict_zeroSumSubmodule`,
  `re_le_neg_one_of_isRoot_charpoly_zeroSumSubmodule`, `euclideanZeroSumSubmodule`,
  `charpoly_restrict_euclideanZeroSumSubmodule`: zero-sum hyperplane restriction and Hurwitz
  spectral bound `Re(z) ≤ -1`.
* `Papers.arxiv_2308_03857.fallingFactorial`, `topSegment`, `principalEigenvector`,
  `sum_principalEigenvector`, `replacementMatrix_transpose_mulVec_principalEigenvector`,
  `principalEigenvector_nonneg`, `forall_principalEigenvector_pos_iff`: principal eigenvector API.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.03857v1`):

* Section 1.3 (`\label{Subsec:notation}`, lines 691--693): `fallingFactorial`,
  `fallingFactorial_natCast`.
* Section 2 (`\label{Sec:Polya}`, lines 789--805) and Section 4 (lines 1373--1383):
  `charpoly_restrict_zeroSumSubmodule`, `re_le_neg_one_of_isRoot_charpoly_zeroSumSubmodule`,
  `re_lt_half_balanceFactor_of_isRoot_zeroSumSubmodule`, `forall_principalEigenvector_pos_iff`.
* Section 3.1 (`Eigenvalues`, lines 1015--1159):
  `charpoly_blockHPrime_sub_one`, `charpoly_replacementMatrix_range`, `charpoly_replacementMatrix`,
  `charpoly_replacementMatrix_transpose`.
* Section 3.2 (`The principal eigenvector`,
  lines 1160--1245): `topSegment`, `principalEigenvector`, `principalEigenvector_block_recurrence`,
  `sum_principalEigenvector`, `replacementMatrix_transpose_mulVec_principalEigenvector`.
* Section 4 (Footnote 1, lines 1261--1265): `balanceFactor_eq_zero_iff`,
  `isUnit_det_replacementMatrix_transpose_iff`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2308_03857

/-! ### Section 3.1: Characteristic Polynomial of `H'ₖ - Iₖ`, `A`, and `Aᵀ` -/

section Charpoly

variable {R : Type*} [CommRing R] {m k : ℕ}

/-- Characteristic polynomial of `H'ₖ - Iₖ` (`\label{Eq:unary}`, lines 1102--1138):
`χ_{H'ₖ - Iₖ}(X) = (X - (m τ₀ - m - 1)) (X + 1)^{k - 1}` for `0 < k`. -/
theorem charpoly_blockHPrime_sub_one (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (hk : 0 < k) :
    (blockHPrime (R := R) mult i m - 1).charpoly =
      (X - C (balanceFactor (R := R) mult m)) * (X + 1) ^ (k - 1) := by
  let u : Fin k → R := fun _ ↦ 1
  let v : Fin k → R := fun c ↦ (m : R) * ((mult c : R) - if c = i then 1 else 0)
  have hvec : blockHPrime (R := R) mult i m = Matrix.vecMulVec u v := by
    ext r c
    simp [u, v, Matrix.vecMulVec_apply]
  have hdot : u ⬝ᵥ v = (m : R) * (∑ j : Fin k, (mult j : R)) - (m : R) := by
    calc u ⬝ᵥ v = ∑ c : Fin k, blockHPrime (R := R) mult i m ⟨0, hk⟩ c := by
          simp [dotProduct, u, v]
      _ = (m : R) * (∑ j : Fin k, (mult j : R)) - (m : R) := sum_blockHPrime_row mult i m ⟨0, hk⟩
  have hpow : (X : R[X]) ^ k = X * X ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact pow_succ' X (k - 1)
  have hchar0 : (blockHPrime (R := R) mult i m).charpoly =
      (X - C ((m : R) * (∑ j : Fin k, (mult j : R)) - (m : R))) * X ^ (k - 1) := by
    rw [hvec, Matrix.charpoly_vecMulVec, Fintype.card_fin, hdot, Polynomial.smul_eq_C_mul, hpow]
    ring
  have hsub : blockHPrime (R := R) mult i m - (1 : Matrix (Fin k) (Fin k) R) =
      blockHPrime (R := R) mult i m - Matrix.scalar (Fin k) (1 : R) := by
    ext r c
    simp [Matrix.scalar_apply]
  rw [hsub, Matrix.charpoly_sub_scalar, hchar0, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_one]
  congr 1
  rw [balanceFactor_def]
  simp only [map_sub, map_one]
  ring

private def simLeft (m k : ℕ) : Matrix (Fin m × Fin k) (Fin m × Fin k) R :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      (if p.1 = q.1 then 1 else 0) - (if p.1.val < m - 1 ∧ q.1.val = m - 1 then 1 else 0)
    else 0

private def simRight (m k : ℕ) : Matrix (Fin m × Fin k) (Fin m × Fin k) R :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      if q.1.val = m - 1 then 1 else if p.1 = q.1 then 1 else 0
    else 0

private lemma simRight_mul_simLeft (hm : 0 < m) :
    simRight (R := R) m k * simLeft m k = 1 := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  ext ⟨s, r⟩ ⟨v, c⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hrc : r = c
  · subst hrc
    have hinner : ∀ u : Fin m,
        (∑ d : Fin k, simRight (R := R) m k (s, r) (u, d) * simLeft m k (u, d) (v, r)) =
          (if u.val = m - 1 then (1 : R) else if s = u then 1 else 0) *
            ((if u = v then 1 else 0) - (if u.val < m - 1 ∧ v.val = m - 1 then 1 else 0)) := by
      intro u
      rw [Finset.sum_eq_single r]
      · simp [simLeft, simRight]
      · intro d _ hdr
        have hrd : r ≠ d := hdr.symm
        simp [simRight, hrd]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hrest : ∀ u ∈ Finset.univ.erase last,
        (if u.val = m - 1 then (1 : R) else if s = u then 1 else 0) *
          ((if u = v then 1 else 0) - (if u.val < m - 1 ∧ v.val = m - 1 then 1 else 0)) =
        if s = u then
          (if u = v then (1 : R) else 0) - (if u.val < m - 1 ∧ v.val = m - 1 then 1 else 0)
        else 0 := by
      intro u hu
      have hu_ne : u.val ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)
      simp [hu_ne]
    rw [Finset.sum_congr rfl hrest]
    by_cases hs : s = last
    · subst hs
      have hzero : (∑ u ∈ Finset.univ.erase last,
          if last = u then
            (if u = v then (1 : R) else 0) - (if u.val < m - 1 ∧ v.val = m - 1 then 1 else 0)
          else 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1.symm]
      rw [hzero, add_zero]
      by_cases hv : last = v <;> simp [last, hv]
    · have hs_mem : s ∈ Finset.univ.erase last := by simp [hs]
      rw [Finset.sum_eq_single s
        (fun u _ hus ↦ by simp [hus.symm])
        (fun h ↦ absurd hs_mem h)]
      have hslt : s.val < m - 1 := by
        have : s.val ≠ m - 1 := fun h ↦ hs (Fin.ext h)
        omega
      by_cases hv : v = last
      · subst hv
        simp [last, hs, hslt]
      · have hv_ne : v.val ≠ m - 1 := fun h ↦ hv (Fin.ext h)
        have hlast_ne : last ≠ v := fun h ↦ hv h.symm
        by_cases hsv : s = v <;> simp [last, hsv, hv_ne, hlast_ne]
  · refine (Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_).trans ?_
    · by_cases hrd : r = d
      · subst hrd
        simp [simLeft, simRight, hrc]
      · simp [simRight, hrd]
    · have hp : (s, r) ≠ (v, c) := fun h ↦ hrc (congrArg Prod.snd h)
      simp [hp]

/-- Column-fiber sum `∑_{u : Fin m} A((s, r), (u, c)) = (H'ₖ - Iₖ)(r, c)`, independent of `s`. -/
private lemma sum_fst_replacementMatrix (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m)
    (s : Fin m) (r c : Fin k) :
    ∑ u : Fin m, replacementMatrix (R := R) mult i m (s, r) (u, c) =
      (blockHPrime (R := R) mult i m - 1) r c := by
  let s₀ : Fin m := ⟨0, hm⟩
  by_cases hs0 : s.val = 0
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have h0 : replacementMatrix (R := R) mult i m (s, r) (s₀, c) = blockH mult i m r c := by
      simp [s₀, hs0]
    rw [h0]
    by_cases hm1 : m = 1
    · have herase : (Finset.univ.erase s₀ : Finset (Fin m)) = ∅ := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
          not_not]
        exact Fin.ext (by omega)
      rw [herase, Finset.sum_empty, add_zero, Matrix.sub_apply, Matrix.one_apply,
        blockHPrime_apply, blockH_apply, hm1, Nat.cast_one]
      split_ifs <;> ring
    · have hm2 : 1 < m := by omega
      let s₁ : Fin m := ⟨1, hm2⟩
      have hs₁_mem : s₁ ∈ Finset.univ.erase s₀ := by simp [s₀, s₁, Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ hs₁_mem]
      have h1 : replacementMatrix (R := R) mult i m (s, r) (s₁, c) =
          ((m - 1 : ℕ) : R) * (if r = c then 1 else 0) := by
        simp [hs0, s₁]
      have hrest : ∑ u ∈ (Finset.univ.erase s₀).erase s₁,
          replacementMatrix (R := R) mult i m (s, r) (u, c) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
        have hu0 : u.val ≠ 0 := fun h ↦ hu.2 (Fin.ext h)
        have hu1 : u.val ≠ 1 := fun h ↦ hu.1 (Fin.ext h)
        simp [hs0, hu0, hu1]
      rw [h1, hrest, add_zero, Nat.cast_sub hm, Nat.cast_one, Matrix.sub_apply, Matrix.one_apply,
        blockHPrime_apply, blockH_apply]
      split_ifs <;> ring
  · have hspos : 0 < s.val := Nat.pos_of_ne_zero hs0
    have hs_mem : s ∈ Finset.univ.erase s₀ := by simp [s₀, hs0, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
      ← Finset.add_sum_erase _ _ hs_mem]
    have h0 : replacementMatrix (R := R) mult i m (s, r) (s₀, c) = blockHPrime mult i m r c := by
      simp [s₀, hs0, hspos]
    have hs_diag : replacementMatrix (R := R) mult i m (s, r) (s, c) =
        -((m - s.val : ℕ) : R) * (if r = c then 1 else 0) := by
      simp [hs0, hspos]
    rw [h0, hs_diag]
    by_cases hlast : s.val + 1 = m
    · have hrest : ∑ u ∈ (Finset.univ.erase s₀).erase s,
          replacementMatrix (R := R) mult i m (s, r) (u, c) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
        have hu0 : u.val ≠ 0 := fun h ↦ hu.2 (Fin.ext h)
        have hus : s ≠ u := Ne.symm hu.1
        have hus1 : u.val ≠ s.val + 1 := by omega
        simp [hs0, hu0, hus, hus1]
      have hsub1 : m - s.val = 1 := by omega
      rw [hrest, add_zero, hsub1, Nat.cast_one, Matrix.sub_apply, Matrix.one_apply]
      split_ifs <;> ring
    · have hlt : s.val + 1 < m := by omega
      let s_next : Fin m := ⟨s.val + 1, hlt⟩
      have hnext_mem : s_next ∈ (Finset.univ.erase s₀).erase s := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have : s.val + 1 = s.val := congrArg Fin.val h; omega
        · have : s.val + 1 = 0 := congrArg Fin.val h; omega
      rw [← Finset.add_sum_erase _ _ hnext_mem]
      have hne : s ≠ s_next := fun h ↦ by
        have : s.val = s.val + 1 := congrArg Fin.val h; omega
      have hnext : replacementMatrix (R := R) mult i m (s, r) (s_next, c) =
          ((m - 1 - s.val : ℕ) : R) * (if r = c then 1 else 0) := by
        simp [hs0, hspos, hne, s_next]
      have hrest : ∑ u ∈ ((Finset.univ.erase s₀).erase s).erase s_next,
          replacementMatrix (R := R) mult i m (s, r) (u, c) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
        have hu1 : u.val ≠ s.val + 1 := fun h ↦ hu.1 (Fin.ext h)
        have hus : s ≠ u := Ne.symm hu.2.1
        have hu0 : u.val ≠ 0 := fun h ↦ hu.2.2 (Fin.ext h)
        simp [hs0, hu0, hus, hu1]
      rw [hnext, hrest, add_zero, Nat.cast_sub (le_of_lt s.isLt), Nat.cast_sub (by omega),
        Nat.cast_sub hm, Nat.cast_one, Matrix.sub_apply, Matrix.one_apply]
      split_ifs <;> ring

private def conjMatrix (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) R :=
  simLeft m k * replacementMatrix mult i m * simRight m k

private lemma simLeft_mul_apply (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m)
    (s u : Fin m) (r c : Fin k) :
    (simLeft (R := R) m k * replacementMatrix (R := R) mult i m) (s, r) (u, c) =
      if s.val < m - 1 then
        replacementMatrix (R := R) mult i m (s, r) (u, c) -
          replacementMatrix (R := R) mult i m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r) (u, c)
      else
        replacementMatrix (R := R) mult i m (s, r) (u, c) := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ t : Fin m,
      (∑ d : Fin k, simLeft (R := R) m k (s, r) (t, d) *
        replacementMatrix (R := R) mult i m (t, d) (u, c)) =
      ((if s = t then (1 : R) else 0) - (if s.val < m - 1 ∧ t.val = m - 1 then 1 else 0)) *
        replacementMatrix (R := R) mult i m (t, r) (u, c) := by
    intro t
    rw [Finset.sum_eq_single r]
    · simp [simLeft]
    · intro d _ hdr
      have hrd : r ≠ d := hdr.symm
      simp [simLeft, hrd]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  simp_rw [hinner]
  simp only [sub_mul, Finset.sum_sub_distrib, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  by_cases hslt : s.val < m - 1
  · simp only [hslt, true_and, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single last]
    · simp [last]
    · intro t _ ht
      have ht_ne : t.val ≠ m - 1 := fun h ↦ ht (Fin.ext h)
      simp [ht_ne]
    · exact fun h ↦ absurd (Finset.mem_univ last) h
  · simp [hslt]

private lemma conjMatrix_apply_last_col (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m)
    (s v : Fin m) (hv : v.val = m - 1) (r c : Fin k) :
    conjMatrix (R := R) mult i m (s, r) (v, c) =
      if s.val = m - 1 then (blockHPrime (R := R) mult i m - 1) r c else 0 := by
  rw [conjMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin m,
      (∑ d : Fin k,
        (simLeft (R := R) m k * replacementMatrix (R := R) mult i m) (s, r) (u, d) *
          simRight (R := R) m k (u, d) (v, c)) =
      (simLeft (R := R) m k * replacementMatrix (R := R) mult i m) (s, r) (u, c) := by
    intro u
    rw [Finset.sum_eq_single c]
    · simp [simRight, hv]
    · intro d _ hdc
      simp [simRight, hdc]
    · exact fun h ↦ absurd (Finset.mem_univ c) h
  simp_rw [hinner, simLeft_mul_apply mult i hm]
  by_cases hs : s.val = m - 1
  · simp only [hs, lt_irrefl, ↓reduceIte]
    exact sum_fst_replacementMatrix (R := R) mult i hm s r c
  · have hslt : s.val < m - 1 := by omega
    simp only [hs, hslt, ↓reduceIte, Finset.sum_sub_distrib,
      sum_fst_replacementMatrix (R := R) mult i hm, sub_self]

private lemma conjMatrix_apply_lt_col (mult : Fin k → ℕ) (i : Fin k)
    (s v : Fin m) (hv : v.val < m - 1) (r c : Fin k) :
    conjMatrix (R := R) mult i m (s, r) (v, c) =
      (simLeft (R := R) m k * replacementMatrix (R := R) mult i m) (s, r) (v, c) := by
  have hv_ne : v.val ≠ m - 1 := by omega
  rw [conjMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single c]
    · simp [simRight, hv_ne]
    · intro d _ hdc
      simp [simRight, hdc]
    · exact fun h ↦ absurd (Finset.mem_univ c) h
  · intro u _ huv
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [simRight, hv_ne, huv]
  · exact fun h ↦ absurd (Finset.mem_univ v) h

private def blockMap (m : ℕ) (p : Fin m × Fin k) : ℕ :=
  if p.1.val = m - 1 then 0 else p.1.val + 1

private lemma conjMatrix_blockTriangular (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m) :
    (conjMatrix (R := R) mult i m).BlockTriangular (blockMap m) := by
  rintro ⟨s, r⟩ ⟨v, c⟩ hlt
  dsimp [blockMap] at hlt
  by_cases hs_last : s.val = m - 1
  · simp [hs_last] at hlt
  · have hslt : s.val < m - 1 := by omega
    by_cases hv_last : v.val = m - 1
    · rw [conjMatrix_apply_last_col mult i hm s v hv_last r c]
      simp [hs_last]
    · have hvlt : v.val < m - 1 := by omega
      simp only [hs_last, hv_last, ↓reduceIte] at hlt
      have hvs : v.val < s.val := by omega
      rw [conjMatrix_apply_lt_col mult i s v hvlt r c, simLeft_mul_apply mult i hm]
      simp only [hslt, ↓reduceIte]
      have hspos : 0 < s.val := by omega
      have hs0 : s.val ≠ 0 := by omega
      have hlast_pos : 0 < m - 1 := by omega
      have hl0 : m - 1 ≠ 0 := by omega
      by_cases hv0 : v.val = 0
      · simp [hspos, hs0, hv0, hlast_pos, hl0]
      · have hne_sv : s ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
        have hne_lv : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) ≠ v := fun h ↦ by
          have : m - 1 = v.val := congrArg Fin.val h; omega
        have hn1 : v.val ≠ s.val + 1 := by omega
        have hn2 : v.val ≠ m - 1 + 1 := by omega
        simp [hspos, hv0, hne_sv, hne_lv, hn1, hn2]

/-- Characteristic polynomial of `replacementMatrix` in `Finset.range (m - 1)` product form. -/
theorem charpoly_replacementMatrix_range (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) :
    (replacementMatrix (R := R) mult i m).charpoly =
      (X - C (balanceFactor (R := R) mult m)) * (X + 1) ^ (k - 1) *
        ∏ s ∈ Finset.range (m - 1), (X + C ((m - s : ℕ) : R)) ^ k := by
  have hconj : (conjMatrix (R := R) mult i m).charpoly =
      (replacementMatrix (R := R) mult i m).charpoly := by
    rw [conjMatrix, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, simRight_mul_simLeft hm,
      Matrix.one_mul]
  rw [← hconj, (conjMatrix_blockTriangular (R := R) mult i hm).charpoly]
  have himg : Finset.image (blockMap (k := k) m) Finset.univ = Finset.range m := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨⟨s, _⟩, rfl⟩
      dsimp [blockMap]
      split_ifs <;> omega
    · intro ha
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨(⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ⟨0, hk⟩), ?_⟩
        simp [blockMap]
      · refine ⟨(⟨a - 1, by omega⟩, ⟨0, hk⟩), ?_⟩
        have hne : a - 1 ≠ m - 1 := by omega
        simp only [blockMap, hne, ↓reduceIte]
        omega
  let fb : ℕ → R[X] := fun a ↦
    ((conjMatrix (R := R) mult i m).toSquareBlock (blockMap m) a).charpoly
  have hrange : (∏ a ∈ Finset.range m, fb a) = fb 0 * ∏ s ∈ Finset.range (m - 1), fb (s + 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Finset.prod_range_succ', mul_comm]
  rw [himg]
  change (∏ a ∈ Finset.range m, fb a) = _
  rw [hrange]
  dsimp [fb]
  congr 1
  · let e₀ : {p : Fin m × Fin k // blockMap m p = 0} ≃ Fin k :=
      { toFun := fun p ↦ p.1.2
        invFun := fun r ↦ ⟨(⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r), by simp [blockMap]⟩
        left_inv := fun ⟨⟨s, r⟩, hp⟩ ↦ by
          dsimp [blockMap] at hp
          have hs : s.val = m - 1 := by split_ifs at hp with h; omega
          exact Subtype.ext (Prod.ext (Fin.ext hs.symm) rfl)
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.charpoly_reindex e₀, ← charpoly_blockHPrime_sub_one mult i m hk]
    congr 1
    ext r c
    change conjMatrix (R := R) mult i m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r)
      (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, c) = (blockHPrime (R := R) mult i m - 1) r c
    rw [conjMatrix_apply_last_col mult i hm _ _ rfl r c]
    simp
  · refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hslt : s < m - 1 := Finset.mem_range.mp hs
    have hsm : s < m := by omega
    let es : {p : Fin m × Fin k // blockMap m p = s + 1} ≃ Fin k :=
      { toFun := fun p ↦ p.1.2
        invFun := fun r ↦ ⟨(⟨s, hsm⟩, r), by simp [blockMap, show s ≠ m - 1 by omega]⟩
        left_inv := fun ⟨⟨u, r⟩, hp⟩ ↦ by
          dsimp [blockMap] at hp
          have hu : u.val = s := by split_ifs at hp with h; omega
          exact Subtype.ext (Prod.ext (Fin.ext hu.symm) rfl)
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.charpoly_reindex es]
    have hdiag : Matrix.reindex es es
        ((conjMatrix (R := R) mult i m).toSquareBlock (blockMap m) (s + 1)) =
        Matrix.diagonal fun _ : Fin k ↦ -((m - s : ℕ) : R) := by
      ext r c
      have hrc : (Matrix.reindex es es
          ((conjMatrix (R := R) mult i m).toSquareBlock (blockMap m) (s + 1))) r c =
          conjMatrix (R := R) mult i m (⟨s, hsm⟩, r) (⟨s, hsm⟩, c) := rfl
      rw [hrc, Matrix.diagonal_apply, conjMatrix_apply_lt_col mult i ⟨s, hsm⟩ ⟨s, hsm⟩ hslt r c,
        simLeft_mul_apply mult i hm]
      simp only [hslt, ↓reduceIte]
      rw [replacementMatrix_apply, replacementMatrix_apply]
      have hlast_pos : 0 < m - 1 := by omega
      have hlast_ne : m - 1 ≠ 0 := by omega
      have hne_ls : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) ≠ ⟨s, hsm⟩ := fun h ↦ by
        have : m - 1 = s := congrArg Fin.val h; omega
      have hn_succ : s ≠ m - 1 + 1 := by omega
      by_cases hs0 : s = 0
      · subst hs0
        simp only [and_self, ↓reduceIte, hlast_ne, false_and, hlast_pos, Nat.sub_zero,
          blockH_apply, blockHPrime_apply]
        split_ifs <;> ring
      · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
        simp only [hs0, and_false, ↓reduceIte, hspos, and_self, hne_ls, hn_succ]
        split_ifs <;> ring
    rw [hdiag, Matrix.charpoly_diagonal]
    simp [sub_neg_eq_add]

/-- Characteristic polynomial of `replacementMatrix` in `Finset.Icc 2 m` form matching Table 1
(`\label{Tab:eigenvalues}`, lines 1142--1159):
`χ_A(X) = (X - θ) (X + 1)^{k-1} ∏_{r=2}^m (X + r)^k`. -/
theorem charpoly_replacementMatrix (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m) (hk : 0 < k) :
    (replacementMatrix (R := R) mult i m).charpoly =
      (X - C (balanceFactor (R := R) mult m)) * (X + 1) ^ (k - 1) *
        ∏ r ∈ Finset.Icc 2 m, (X + C (r : R)) ^ k := by
  rw [charpoly_replacementMatrix_range mult i hm hk]
  congr 1
  refine Finset.prod_bij (fun s _ ↦ m - s)
    (fun s hs ↦ by
      have := Finset.mem_range.mp hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have := Finset.mem_range.mp hs₁
      have := Finset.mem_range.mp hs₂
      omega)
    (fun r hr ↦ by
      rcases Finset.mem_Icc.mp hr with ⟨hr2, hrm⟩
      exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-- Characteristic polynomial of `Aᵀ` (`\label{Tab:eigenvalues}`, lines 1139--1159). -/
theorem charpoly_replacementMatrix_transpose (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) :
    (replacementMatrix (R := R) mult i m)ᵀ.charpoly =
      (X - C (balanceFactor (R := R) mult m)) * (X + 1) ^ (k - 1) *
        ∏ r ∈ Finset.Icc 2 m, (X + C (r : R)) ^ k := by
  rw [Matrix.charpoly_transpose, charpoly_replacementMatrix mult i hm hk]

/-- Determinant of `Aᵀ` over any commutative ring `R` when `0 < m` and `0 < k`:
`det(Aᵀ) = (-1)^{mk + 1} · balanceFactor mult m · ∏_{r=2}^m r^k`. -/
theorem det_replacementMatrix_transpose (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) :
    (replacementMatrix (R := R) mult i m)ᵀ.det =
      (-1 : R) ^ (m * k + 1) * balanceFactor (R := R) mult m *
        ∏ r ∈ Finset.Icc 2 m, (r : R) ^ k := by
  have hev := Matrix.eval_charpoly (replacementMatrix (R := R) mult i m)ᵀ 0
  rw [map_zero, zero_sub, Matrix.det_neg, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    charpoly_replacementMatrix_transpose mult i hm hk] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_prod, zero_sub,
    zero_add, one_pow, mul_one] at hev
  have hsign : (-1 : R) ^ (m * k) * ((-1 : R) ^ (m * k) *
      (replacementMatrix (R := R) mult i m)ᵀ.det) =
      (replacementMatrix (R := R) mult i m)ᵀ.det := by
    rw [← mul_assoc, ← mul_pow]
    ring
  rw [← hsign, ← hev, pow_succ]
  ring

end Charpoly

/-! ### Footnote 1 Invertibility and Zero-Sum Hyperplane Spectral Gap -/

section SpectralGap

variable {F : Type*} [Field F] [CharZero F] {m k : ℕ}

/-- Footnote 1 vanishing criterion (lines 1262--1265): over a characteristic-zero field `F` with
`0 < m` and `2 ≤ ∑ j, mult j`, the principal eigenvalue `balanceFactor mult m` vanishes if and only
if `m = 1` and `∑ j, mult j = 2`. -/
theorem balanceFactor_eq_zero_iff (mult : Fin k → ℕ) (hm : 0 < m)
    (htau : 2 ≤ ∑ j : Fin k, mult j) :
    balanceFactor (R := F) mult m = 0 ↔ m = 1 ∧ ∑ j : Fin k, mult j = 2 := by
  have hle1 : m ≤ m * ∑ j : Fin k, mult j := by
    have : m * 2 ≤ m * ∑ j : Fin k, mult j := Nat.mul_le_mul_left m htau
    omega
  have hle2 : 1 ≤ m * (∑ j : Fin k, mult j) - m := by
    have : m * 2 ≤ m * ∑ j : Fin k, mult j := Nat.mul_le_mul_left m htau
    omega
  have hcast : balanceFactor (R := F) mult m =
      ((m * (∑ j : Fin k, mult j) - m - 1 : ℕ) : F) := by
    rw [balanceFactor_def, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_sum,
      Nat.cast_one]
  rw [hcast, Nat.cast_eq_zero]
  constructor
  · intro h0
    have hprod : m * ((∑ j : Fin k, mult j) - 1) = 1 := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    rcases mul_eq_one.mp hprod with ⟨hm1, hsub1⟩
    exact ⟨hm1, by omega⟩
  · rintro ⟨rfl, hsum2⟩
    omega

/-- Complete Footnote 1 invertibility equivalence (lines 1262--1265): for `0 < m`, `0 < k`, and
`2 ≤ ∑ j, mult j`, `Aᵀ` is invertible over `F` if and only if `¬(m = 1 ∧ ∑ j, mult j = 2)`. -/
theorem isUnit_det_replacementMatrix_transpose_iff (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) (htau : 2 ≤ ∑ j : Fin k, mult j) :
    IsUnit (replacementMatrix (R := F) mult i m)ᵀ.det ↔
      ¬ (m = 1 ∧ ∑ j : Fin k, mult j = 2) := by
  rw [isUnit_iff_ne_zero, det_replacementMatrix_transpose mult i hm hk,
    ← balanceFactor_eq_zero_iff (F := F) mult hm htau]
  have hsign : (-1 : F) ^ (m * k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hprod : (∏ r ∈ Finset.Icc 2 m, (r : F) ^ k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero k ?_
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    exact Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hne hbal
    apply hne
    rw [hbal, mul_zero, zero_mul]
  · intro hbal
    exact mul_ne_zero (mul_ne_zero hsign hbal) hprod

/-- Whenever `0 < m`, `2 ≤ ∑ j, mult j`, and `¬(m = 1 ∧ ∑ j, mult j = 2)`, the real balance factor
satisfies `1 ≤ balanceFactor mult m` (and hence `0 < balanceFactor mult m`). -/
theorem one_le_balanceFactor_of_ne (mult : Fin k → ℕ) (hm : 0 < m)
    (htau : 2 ≤ ∑ j : Fin k, mult j) (hne : ¬ (m = 1 ∧ ∑ j : Fin k, mult j = 2)) :
    (1 : ℝ) ≤ balanceFactor (R := ℝ) mult m := by
  have hpos : 1 ≤ m * (∑ j : Fin k, mult j) - m - 1 := by
    by_cases hm1 : m = 1
    · subst hm1
      have : 3 ≤ ∑ j : Fin k, mult j := by omega
      omega
    · have hm2 : 2 ≤ m := by omega
      have hsub : 2 * 1 ≤ m * ((∑ j : Fin k, mult j) - 1) := Nat.mul_le_mul hm2 (by omega)
      rw [Nat.mul_sub_left_distrib, mul_one] at hsub
      omega
  have hcast : ((1 : ℕ) : ℝ) ≤ ((m * (∑ j : Fin k, mult j) - m - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hpos
  have hle1 : m ≤ m * ∑ j : Fin k, mult j := by
    have : m * 2 ≤ m * ∑ j : Fin k, mult j := Nat.mul_le_mul_left m htau
    omega
  have hle2 : 1 ≤ m * (∑ j : Fin k, mult j) - m := by omega
  rwa [Nat.cast_one, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_sum,
    Nat.cast_one, ← balanceFactor_def] at hcast

/-- Strict positivity `0 < balanceFactor mult m` over `ℝ` for every invertible tenable parameter
choice (`0 < m`, `2 ≤ ∑ j, mult j`, and `(m, τ₀) ≠ (1, 2)`). -/
theorem balanceFactor_pos_of_ne (mult : Fin k → ℕ) (hm : 0 < m)
    (htau : 2 ≤ ∑ j : Fin k, mult j) (hne : ¬ (m = 1 ∧ ∑ j : Fin k, mult j = 2)) :
    (0 : ℝ) < balanceFactor (R := ℝ) mult m :=
  lt_of_lt_of_le zero_lt_one (one_le_balanceFactor_of_ne mult hm htau hne)

/-- All-ones vector on `Fin m × Fin k`. -/
def onesVec (m k : ℕ) : Fin m × Fin k → ℝ :=
  fun _ ↦ 1

@[simp]
theorem onesVec_apply (p : Fin m × Fin k) : onesVec m k p = 1 := by rfl

/-- Right-eigenvector identity `A *ᵥ 1 = θ • 1` reflecting constant row sums `θ = balanceFactor`. -/
theorem replacementMatrix_mulVec_onesVec (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m) :
    replacementMatrix (R := ℝ) mult i m *ᵥ onesVec m k =
      balanceFactor (R := ℝ) mult m • onesVec m k := by
  ext p
  simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact replacementMatrix_rowSum mult i hm p

/-- One-dimensional submodule `ℝ ∙ 1` spanned by `onesVec m k`. -/
def onesSubmodule (m k : ℕ) : Submodule ℝ (Fin m × Fin k → ℝ) :=
  ℝ ∙ onesVec m k

/-- Invariance of `onesSubmodule m k` under `replacementMatrix mult i m` when `0 < m`. -/
theorem onesSubmodule_invariant (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m) :
    ∀ u ∈ onesSubmodule m k, replacementMatrix (R := ℝ) mult i m *ᵥ u ∈ onesSubmodule m k := by
  intro u hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  rw [Matrix.mulVec_smul, replacementMatrix_mulVec_onesVec mult i hm, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨c * balanceFactor (R := ℝ) mult m, rfl⟩

open PaperLib in
/-- Zero-sum hyperplane `{w : Fin m × Fin k → ℝ | ∑ p, w p = 0}`, realized as the dot-product
orthogonal complement `Matrix.dotOrthogonal (onesSubmodule m k)`. -/
def zeroSumSubmodule (m k : ℕ) : Submodule ℝ (Fin m × Fin k → ℝ) :=
  Matrix.dotOrthogonal (onesSubmodule m k)

@[simp]
theorem mem_zeroSumSubmodule_iff {w : Fin m × Fin k → ℝ} :
    w ∈ zeroSumSubmodule m k ↔ ∑ p : Fin m × Fin k, w p = 0 := by
  simp only [zeroSumSubmodule, PaperLib.Matrix.mem_dotOrthogonal_iff, onesSubmodule,
    Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    simpa [dotProduct] using h 1
  · intro h c
    rw [dotProduct_smul, smul_eq_mul]
    simp [dotProduct, h]

/-- Invariance of `zeroSumSubmodule m k` under `Aᵀ` when `0 < m`. -/
theorem zeroSumSubmodule_invariant_transpose (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m) :
    ∀ w ∈ zeroSumSubmodule m k,
      (replacementMatrix (R := ℝ) mult i m)ᵀ *ᵥ w ∈ zeroSumSubmodule m k :=
  PaperLib.Matrix.dotOrthogonal_mem_invtSubmodule_transpose (replacementMatrix (R := ℝ) mult i m)
    (onesSubmodule_invariant mult i hm)

private lemma charpoly_restrict_onesSubmodule (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) :
    ((replacementMatrix (R := ℝ) mult i m).mulVecLin.restrict
      (onesSubmodule_invariant mult i hm)).charpoly =
      X - C (balanceFactor (R := ℝ) mult m) := by
  let p₀ : Fin m × Fin k := (⟨0, hm⟩, ⟨0, hk⟩)
  let e : (Fin 1 → ℝ) ≃ₗ[ℝ] onesSubmodule m k :=
    { toFun := fun f ↦ ⟨f 0 • onesVec m k, Submodule.mem_span_singleton.mpr ⟨f 0, rfl⟩⟩
      map_add' := fun f g ↦ Subtype.ext (by simp [add_smul])
      map_smul' := fun c f ↦ Subtype.ext (by simp [mul_smul])
      invFun := fun u _ ↦ u.1 p₀
      left_inv := fun f ↦ by
        ext x
        rw [Subsingleton.elim x 0]
        simp
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        ext p
        simp }
  have hconj : e.symm.conj
      ((replacementMatrix (R := ℝ) mult i m).mulVecLin.restrict
        (onesSubmodule_invariant mult i hm)) =
      (Matrix.diagonal fun _ : Fin 1 ↦ balanceFactor (R := ℝ) mult m).mulVecLin := by
    refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
    rw [Subsingleton.elim x 0]
    change ((replacementMatrix (R := ℝ) mult i m) *ᵥ (f 0 • onesVec m k)) p₀ =
      ((Matrix.diagonal fun _ : Fin 1 ↦ balanceFactor (R := ℝ) mult m) *ᵥ f) 0
    rw [Matrix.mulVec_smul, replacementMatrix_mulVec_onesVec mult i hm]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq]
    ring
  rw [← LinearEquiv.charpoly_conj e.symm, hconj, Matrix.charpoly_mulVecLin,
    Matrix.charpoly_diagonal]
  simp

/-- Characteristic polynomial of `Aᵀ` restricted to `zeroSumSubmodule m k`: factoring out the
principal eigenvalue `θ` on `ℝ ∙ 1` leaves purely negative integer roots `-1, -2, …, -m`. -/
theorem charpoly_restrict_zeroSumSubmodule (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) :
    ((replacementMatrix (R := ℝ) mult i m)ᵀ.mulVecLin.restrict
      (zeroSumSubmodule_invariant_transpose mult i hm)).charpoly =
      (X + 1) ^ (k - 1) * ∏ r ∈ Finset.Icc 2 m, (X + C (r : ℝ)) ^ k := by
  have hfact := PaperLib.Matrix.charpoly_restrict_mul_charpoly_restrict_dotOrthogonal
    (replacementMatrix (R := ℝ) mult i m) (onesSubmodule_invariant mult i hm)
  rw [charpoly_restrict_onesSubmodule mult i hm hk,
    charpoly_replacementMatrix (R := ℝ) mult i hm hk, mul_assoc] at hfact
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) hfact

/-- Transfer of the zero-sum characteristic polynomial across any `ℝ`-linear equivalence
`e : W ≃ₗ[ℝ] zeroSumSubmodule m k` intertwining `φ : Module.End ℝ W` with `Aᵀ`. -/
theorem charpoly_conj_zeroSumSubmodule {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (mult : Fin k → ℕ) (i : Fin k) (hm : 0 < m) (hk : 0 < k)
    (φ : Module.End ℝ W) (e : W ≃ₗ[ℝ] zeroSumSubmodule m k)
    (hφ : ∀ x : W, (e (φ x) : Fin m × Fin k → ℝ) =
      (replacementMatrix (R := ℝ) mult i m)ᵀ *ᵥ (e x : Fin m × Fin k → ℝ)) :
    φ.charpoly = (X + 1) ^ (k - 1) * ∏ r ∈ Finset.Icc 2 m, (X + C (r : ℝ)) ^ k := by
  have heq : e.conj φ = (replacementMatrix (R := ℝ) mult i m)ᵀ.mulVecLin.restrict
      (zeroSumSubmodule_invariant_transpose mult i hm) := by
    refine LinearMap.ext fun u ↦ Subtype.ext ?_
    change (e (φ (e.symm u)) : Fin m × Fin k → ℝ) =
      (replacementMatrix (R := ℝ) mult i m)ᵀ *ᵥ (u : Fin m × Fin k → ℝ)
    rw [hφ (e.symm u), e.apply_symm_apply]
  rw [← LinearEquiv.charpoly_conj e, heq, charpoly_restrict_zeroSumSubmodule mult i hm hk]

/-- Zero-sum hyperplane inside `EuclideanSpace ℝ (Fin m × Fin k)`. -/
def euclideanZeroSumSubmodule (m k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin k)) where
  carrier := {u | ∑ p : Fin m × Fin k, u p = 0}
  add_mem' {u v} hu hv := by
    change ∑ p : Fin m × Fin k, (u + v) p = 0
    simp_rw [PiLp.add_apply]
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    change ∑ p : Fin m × Fin k, (c • u) p = 0
    simp_rw [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hu, mul_zero]

@[simp]
theorem mem_euclideanZeroSumSubmodule_iff {u : EuclideanSpace ℝ (Fin m × Fin k)} :
    u ∈ euclideanZeroSumSubmodule m k ↔ ∑ p : Fin m × Fin k, u p = 0 := Iff.rfl

/-- Canonical linear equivalence `euclideanZeroSumSubmodule m k ≃ₗ[ℝ] zeroSumSubmodule m k`. -/
noncomputable def euclideanZeroSumEquiv (m k : ℕ) :
    euclideanZeroSumSubmodule m k ≃ₗ[ℝ] zeroSumSubmodule m k where
  toFun u := ⟨(EuclideanSpace.equiv (Fin m × Fin k) ℝ) u.1,
    mem_zeroSumSubmodule_iff.mpr u.2⟩
  map_add' u v := Subtype.ext (by ext p; simp)
  map_smul' c u := Subtype.ext (by ext p; simp)
  invFun w := ⟨(EuclideanSpace.equiv (Fin m × Fin k) ℝ).symm w.1,
    mem_zeroSumSubmodule_iff.mp w.2⟩
  left_inv u := Subtype.ext (by ext p; simp)
  right_inv w := Subtype.ext (by ext p; simp)

/-- Invariance of `euclideanZeroSumSubmodule m k` under the Euclidean endomorphism induced by
`Aᵀ`. -/
theorem euclideanZeroSumSubmodule_invariant_transpose (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) :
    ∀ u ∈ euclideanZeroSumSubmodule m k,
      (EuclideanSpace.equiv (Fin m × Fin k) ℝ).symm
        ((replacementMatrix (R := ℝ) mult i m)ᵀ *ᵥ
          (EuclideanSpace.equiv (Fin m × Fin k) ℝ) u) ∈
      euclideanZeroSumSubmodule m k := by
  intro u hu
  have hw := zeroSumSubmodule_invariant_transpose mult i hm _ (mem_zeroSumSubmodule_iff.mpr hu)
  exact mem_zeroSumSubmodule_iff.mp hw

/-- Characteristic polynomial of the Euclidean `Aᵀ` operator restricted to
`euclideanZeroSumSubmodule m k`. -/
theorem charpoly_restrict_euclideanZeroSumSubmodule (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) :
    ((((EuclideanSpace.equiv (Fin m × Fin k) ℝ).toLinearEquiv.symm.conj
      (replacementMatrix (R := ℝ) mult i m)ᵀ.mulVecLin)).restrict
      (euclideanZeroSumSubmodule_invariant_transpose mult i hm)).charpoly =
      (X + 1) ^ (k - 1) * ∏ r ∈ Finset.Icc 2 m, (X + C (r : ℝ)) ^ k := by
  refine charpoly_conj_zeroSumSubmodule mult i hm hk _ (euclideanZeroSumEquiv m k) fun u ↦ ?_
  rfl

/-- Hurwitz bound on the zero-sum characteristic polynomial: every complex root `z : ℂ` of
`(X + 1)^{k-1} ∏_{r=2}^m (X + r)^k` satisfies `z.re ≤ -1`. -/
theorem re_le_neg_one_of_aeval_zeroSumPoly_eq_zero {z : ℂ}
    (hz : Polynomial.aeval z
      ((X + 1 : ℝ[X]) ^ (k - 1) * ∏ r ∈ Finset.Icc 2 m, (X + C (r : ℝ)) ^ k) = 0) :
    z.re ≤ -1 := by
  simp_rw [map_natCast C] at hz
  simp only [map_mul, map_pow, map_add, aeval_X, map_one, map_prod, map_natCast] at hz
  rcases mul_eq_zero.mp hz with h1 | hprod
  · have hz1 : z + 1 = 0 := eq_zero_of_pow_eq_zero h1
    have hre : (z + 1).re = 0 := by rw [hz1, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  · rcases Finset.prod_eq_zero_iff.mp hprod with ⟨r, hr, hzr⟩
    have hzr0 : z + (r : ℂ) = 0 := eq_zero_of_pow_eq_zero hzr
    have hre : (z + (r : ℂ)).re = 0 := by rw [hzr0, Complex.zero_re]
    simp only [Complex.add_re, Complex.natCast_re] at hre
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr (Finset.mem_Icc.mp hr).1
    linarith

/-- Every complex eigenvalue `z : ℂ` of `Aᵀ` restricted to `zeroSumSubmodule m k` satisfies
`z.re ≤ -1`. -/
theorem re_le_neg_one_of_isRoot_charpoly_zeroSumSubmodule (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) {z : ℂ}
    (hz : (((replacementMatrix (R := ℝ) mult i m)ᵀ.mulVecLin.restrict
      (zeroSumSubmodule_invariant_transpose mult i hm)).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z) :
    z.re ≤ -1 := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
    charpoly_restrict_zeroSumSubmodule mult i hm hk] at hz
  exact re_le_neg_one_of_aeval_zeroSumPoly_eq_zero hz

/-- Small-index spectral gap `Re(z) < θ / 2` (and `Re(z) < θ`) for every complex eigenvalue `z` of
`Aᵀ` on `zeroSumSubmodule m k` whenever `0 < balanceFactor mult m` (Section 2, line 804 and
Section 4, line 1376). -/
theorem re_lt_half_balanceFactor_of_isRoot_zeroSumSubmodule (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hk : 0 < k) (hbal : (0 : ℝ) < balanceFactor (R := ℝ) mult m) {z : ℂ}
    (hz : (((replacementMatrix (R := ℝ) mult i m)ᵀ.mulVecLin.restrict
      (zeroSumSubmodule_invariant_transpose mult i hm)).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z) :
    z.re < balanceFactor (R := ℝ) mult m / 2 ∧ z.re < balanceFactor (R := ℝ) mult m := by
  have hle := re_le_neg_one_of_isRoot_charpoly_zeroSumSubmodule mult i hm hk hz
  exact ⟨by linarith, by linarith⟩

end SpectralGap

/-! ### Section 3.2: Falling Factorials and Principal Eigenvector -/

section PrincipalEigenvector

variable {m k : ℕ}

/-- Real falling factorial `(x)_r = x (x - 1) ⋯ (x - r + 1)` with `(x)_0 = 1`
(`\label{Subsec:notation}`, lines 691--693). -/
def fallingFactorial (x : ℝ) (r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, (x - (j : ℝ))

theorem fallingFactorial_def (x : ℝ) (r : ℕ) :
    fallingFactorial x r = ∏ j ∈ Finset.range r, (x - (j : ℝ)) := by rfl

@[simp]
theorem fallingFactorial_zero (x : ℝ) : fallingFactorial x 0 = 1 := by
  simp [fallingFactorial]

@[simp]
theorem fallingFactorial_succ (x : ℝ) (r : ℕ) :
    fallingFactorial x (r + 1) = fallingFactorial x r * (x - (r : ℝ)) := by
  simp [fallingFactorial, Finset.prod_range_succ]

theorem fallingFactorial_one (x : ℝ) : fallingFactorial x 1 = x := by
  simp

/-- Compatibility with `Nat.descFactorial` on natural-number arguments:
`fallingFactorial (n : ℝ) r = (n.descFactorial r : ℝ)` for all `n, r : ℕ`. -/
theorem fallingFactorial_natCast (n r : ℕ) :
    fallingFactorial (n : ℝ) r = (Nat.descFactorial n r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hle : r ≤ n
    · rw [fallingFactorial_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle,
        mul_comm]
    · have hlt : n < r + 1 := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, fallingFactorial_def]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)

/-- Top `k`-segment `y₁` of the principal eigenvector (`\label{Eq:topblock}`, lines 1233--1244). -/
noncomputable def topSegment (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (j : Fin k) : ℝ :=
  ((m : ℝ) / ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1)) *
    ((mult j : ℝ) - if j = i then 1 else 0)

theorem topSegment_def (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (j : Fin k) :
    topSegment mult i m j =
      ((m : ℝ) / ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1)) *
        ((mult j : ℝ) - if j = i then 1 else 0) := by rfl

@[simp]
theorem topSegment_apply (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (j : Fin k) :
    topSegment mult i m j =
      ((m : ℝ) / ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1)) *
        ((mult j : ℝ) - if j = i then 1 else 0) := by rfl

/-- `ℓ¹`-normalized principal eigenvector `v₁ ∈ ℝ^{mk}` of `Aᵀ` (`\label{Eq:recalgorithm}`,
lines 1202--1204). -/
noncomputable def principalEigenvector (mult : Fin k → ℕ) (i : Fin k) (m : ℕ)
    (p : Fin m × Fin k) : ℝ :=
  (fallingFactorial ((m : ℝ) - 1) p.1.val /
    fallingFactorial ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 2) p.1.val) *
    topSegment mult i m p.2

theorem principalEigenvector_def (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    principalEigenvector mult i m = fun p ↦
      (fallingFactorial ((m : ℝ) - 1) p.1.val /
        fallingFactorial ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 2) p.1.val) *
        topSegment mult i m p.2 := by rfl

@[simp]
theorem principalEigenvector_apply (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (p : Fin m × Fin k) :
    principalEigenvector mult i m p =
      (fallingFactorial ((m : ℝ) - 1) p.1.val /
        fallingFactorial ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 2) p.1.val) *
        topSegment mult i m p.2 := by rfl

/-- Strict positivity `0 < m τ₀ - 1` of the `topSegment` denominator when `0 < m` and
`2 ≤ ∑ l, mult l`. -/
theorem mul_sum_mult_sub_one_pos (mult : Fin k → ℕ) (hm : 0 < m)
    (htau : 2 ≤ ∑ l : Fin k, mult l) :
    (0 : ℝ) < (m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have htau2 : (2 : ℝ) ≤ ∑ l : Fin k, (mult l : ℝ) := by exact_mod_cast htau
  nlinarith

/-- Strict positivity of every falling-factorial denominator `(m τ₀ - 2)_s` (`s : Fin m`) when
`2 ≤ ∑ l, mult l` (including `m = 1, τ₀ = 2` where `s = 0`). -/
theorem fallingFactorial_denom_pos (mult : Fin k → ℕ)
    (htau : 2 ≤ ∑ l : Fin k, mult l) (s : Fin m) :
    (0 : ℝ) < fallingFactorial ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 2) s.val := by
  rw [fallingFactorial_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj_lt : j < s.val := Finset.mem_range.mp hj
  have hjm : j + 2 ≤ m := by omega
  have hmul : m * 2 ≤ m * ∑ l : Fin k, mult l := Nat.mul_le_mul_left m htau
  have hnat : j + 2 < m * ∑ l : Fin k, mult l := by omega
  have hcast : ((j + 2 : ℕ) : ℝ) < ((m * ∑ l : Fin k, mult l : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hnat
  push_cast at hcast
  linarith

/-- Strict positivity of every falling-factorial numerator `(m - 1)_s` for `s : Fin m`. -/
theorem fallingFactorial_num_pos (s : Fin m) :
    (0 : ℝ) < fallingFactorial ((m : ℝ) - 1) s.val := by
  rw [fallingFactorial_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj_lt : j < s.val := Finset.mem_range.mp hj
  have hjm : j + 1 < m := by omega
  have hcast : ((j + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hjm
  push_cast at hcast
  linarith

/-- Block recurrence (`\label{Eq:recalgorithm}`, lines 1196--1198): for `s : Fin m` with
`0 < s.val`, `(m - s) y_{s-1} - (m - s) y_s = λ₁ y_s`. -/
theorem principalEigenvector_block_recurrence (mult : Fin k → ℕ) (i : Fin k)
    (htau : 2 ≤ ∑ l : Fin k, mult l)
    (s : Fin m) (hs : 0 < s.val) (j : Fin k) :
    ((m - s.val : ℕ) : ℝ) *
        principalEigenvector mult i m (⟨s.val - 1, by omega⟩, j) -
      ((m - s.val : ℕ) : ℝ) * principalEigenvector mult i m (s, j) =
      balanceFactor (R := ℝ) mult m * principalEigenvector mult i m (s, j) := by
  let M : ℝ := (m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 2
  have hs_eq : s.val = (s.val - 1) + 1 := by omega
  have hd_prev : (0 : ℝ) < fallingFactorial M (s.val - 1) :=
    fallingFactorial_denom_pos mult htau ⟨s.val - 1, by omega⟩
  have hd_curr : (0 : ℝ) < fallingFactorial M s.val :=
    fallingFactorial_denom_pos mult htau s
  have hfac_ne : M - ((s.val - 1 : ℕ) : ℝ) ≠ 0 := by
    intro h0
    rw [hs_eq, fallingFactorial_succ, h0, mul_zero] at hd_curr
    exact lt_irrefl 0 hd_curr
  have hnum_step : ((m : ℝ) - 1) - ((s.val - 1 : ℕ) : ℝ) = ((m - s.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs, Nat.cast_sub (le_of_lt s.isLt), Nat.cast_one]
    ring
  have hden_step : M - ((s.val - 1 : ℕ) : ℝ) =
      ((m - s.val : ℕ) : ℝ) + balanceFactor (R := ℝ) mult m := by
    dsimp [M]
    rw [balanceFactor_def, Nat.cast_sub hs, Nat.cast_sub (le_of_lt s.isLt), Nat.cast_one]
    ring
  simp only [principalEigenvector_apply]
  conv_rhs => rw [hs_eq]
  conv_lhs => enter [2, 2, 1]; rw [hs_eq]
  rw [fallingFactorial_succ, fallingFactorial_succ, hnum_step]
  have hd_prev_ne : fallingFactorial M (s.val - 1) ≠ 0 := ne_of_gt hd_prev
  rw [hden_step] at hfac_ne ⊢
  field_simp [hd_prev_ne, hfac_ne]
  ring

private lemma sum_fallingFactorial_ratio (mult : Fin k → ℕ) (hm : 0 < m)
    (htau : 2 ≤ ∑ l : Fin k, mult l) :
    (∑ s : Fin m,
      fallingFactorial ((m : ℝ) - 1) s.val /
        fallingFactorial ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 2) s.val) =
      ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1) /
        ((m : ℝ) * ((∑ l : Fin k, (mult l : ℝ)) - 1)) := by
  let τ : ℝ := ∑ l : Fin k, (mult l : ℝ)
  have hτ2 : (2 : ℝ) ≤ τ := by
    dsimp [τ]
    exact_mod_cast htau
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ1_ne : τ - 1 ≠ 0 := by linarith
  by_cases hm1 : m = 1
  · subst hm1
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp only [Fin.val_zero, fallingFactorial_zero, div_one, Nat.cast_one, one_mul]
    rw [div_self hτ1_ne]
  · have hm2 : 2 ≤ m := by omega
    let M : ℝ := (m : ℝ) * τ - 2
    have hM_denom : ∀ r ≤ m, (0 : ℝ) < fallingFactorial M r := by
      intro r hr
      rw [fallingFactorial_def]
      refine Finset.prod_pos fun j hj ↦ ?_
      have hj_lt : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hr
      have hjm : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj_lt
      have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      dsimp [M]
      nlinarith
    have hD : M + 2 - (m : ℝ) = (m : ℝ) * (τ - 1) := by dsimp [M]; ring
    have hD_ne : M + 2 - (m : ℝ) ≠ 0 := by
      rw [hD]
      exact mul_ne_zero hm_ne hτ1_ne
    let F : ℕ → ℝ := fun r ↦
      ((M + 1 - (r : ℝ)) / (M + 2 - (m : ℝ))) *
        (fallingFactorial ((m : ℝ) - 1) r / fallingFactorial M r)
    have htele : ∀ r < m,
        fallingFactorial ((m : ℝ) - 1) r / fallingFactorial M r = F r - F (r + 1) := by
      intro r hr
      have hd_r : fallingFactorial M r ≠ 0 := ne_of_gt (hM_denom r (le_of_lt hr))
      have hd_r1 : fallingFactorial M (r + 1) ≠ 0 := ne_of_gt (hM_denom (r + 1) hr)
      have hMr_ne : M - (r : ℝ) ≠ 0 := by
        intro h0
        rw [fallingFactorial_succ, h0, mul_zero] at hd_r1
        exact hd_r1 rfl
      dsimp [F]
      rw [fallingFactorial_succ, fallingFactorial_succ, Nat.cast_add, Nat.cast_one]
      have hring : M + 1 - ((r : ℝ) + 1) = M - (r : ℝ) := by ring
      rw [hring]
      field_simp [hD_ne, hd_r, hMr_ne]
      ring
    have hFm : F m = 0 := by
      have hnum0 : fallingFactorial ((m : ℝ) - 1) m = 0 := by
        rw [fallingFactorial_def]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m - 1 < m)) ?_
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_self]
      simp [F, hnum0]
    rw [Fin.sum_univ_eq_sum_range
      (fun r ↦ fallingFactorial ((m : ℝ) - 1) r / fallingFactorial M r) m,
      Finset.sum_congr rfl fun r hr ↦ htele r (Finset.mem_range.mp hr),
      Finset.sum_range_sub' F m, hFm, sub_zero]
    dsimp [F, M, τ]
    simp only [Nat.cast_zero, sub_zero, fallingFactorial_zero, div_one, mul_one]
    congr 1
    ring

/-- Exact `ℓ¹`-normalization `∑ p, principalEigenvector mult i m p = 1` (Section 3.2, line 1217). -/
theorem sum_principalEigenvector (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (htau : 2 ≤ ∑ l : Fin k, mult l) :
    ∑ p : Fin m × Fin k, principalEigenvector mult i m p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [principalEigenvector_apply, ← Finset.mul_sum]
  rw [ ← Finset.sum_mul, sum_fallingFactorial_ratio mult hm htau]
  have htop : ∑ j : Fin k, topSegment mult i m j =
      ((m : ℝ) / ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1)) *
        ((∑ l : Fin k, (mult l : ℝ)) - 1) := by
    simp only [topSegment_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [htop]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ1_ne : (∑ l : Fin k, (mult l : ℝ)) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ∑ l : Fin k, (mult l : ℝ) := by exact_mod_cast htau
    linarith
  have hden_ne : (m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1 ≠ 0 :=
    ne_of_gt (mul_sum_mult_sub_one_pos mult hm htau)
  field_simp [hm_ne, hτ1_ne, hden_ne]

/-- Principal eigenvector equation `Aᵀ *ᵥ v₁ = θ • v₁` (`\label{Eq:recalgorithm}`, lines
1168--1244). -/
theorem replacementMatrix_transpose_mulVec_principalEigenvector (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (htau : 2 ≤ ∑ l : Fin k, mult l) :
    (replacementMatrix (R := ℝ) mult i m)ᵀ *ᵥ principalEigenvector mult i m =
      balanceFactor (R := ℝ) mult m • principalEigenvector mult i m := by
  ext ⟨sr, lr⟩
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hsr0 : sr.val = 0
  · have hsr_eq : sr = ⟨0, hm⟩ := Fin.ext hsr0
    subst sr
    have hrow : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := ℝ) mult i m)ᵀ (⟨0, hm⟩, lr) t =
          (m : ℝ) * ((mult lr : ℝ) - if lr = i then 1 else 0) -
            if t = (⟨0, hm⟩, lr) then (m : ℝ) else 0 := by
      rintro ⟨t, c⟩
      simp only [Matrix.transpose_apply, replacementMatrix_apply, Prod.mk.injEq]
      by_cases ht0 : t.val = 0
      · have ht_eq : t = ⟨0, hm⟩ := Fin.ext ht0
        subst t
        simp only [↓reduceIte, and_self, true_and, blockH_apply]
        split_ifs <;> ring
      · have htpos : 0 < t.val := Nat.pos_of_ne_zero ht0
        have ht_ne : t ≠ ⟨0, hm⟩ := fun h ↦ ht0 (congrArg Fin.val h)
        simp only [ht0, htpos, ht_ne, false_and, and_true, ↓reduceIte, blockHPrime_apply]
        ring
    have hexp : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := ℝ) mult i m)ᵀ (⟨0, hm⟩, lr) t *
          principalEigenvector mult i m t =
        (m : ℝ) * ((mult lr : ℝ) - if lr = i then 1 else 0) *
          principalEigenvector mult i m t -
        if t = (⟨0, hm⟩, lr) then (m : ℝ) * principalEigenvector mult i m t else 0 := by
      intro t
      rw [hrow t]
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    rw [sum_principalEigenvector mult i hm htau]
    simp only [Finset.mem_univ, ↓reduceIte, mul_one, principalEigenvector_apply,
      fallingFactorial_zero, div_one, one_mul, topSegment_apply, balanceFactor_def]
    have hden_ne : (m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1 ≠ 0 :=
      ne_of_gt (mul_sum_mult_sub_one_pos mult hm htau)
    field_simp [hden_ne]
    ring
  · have hsrpos : 0 < sr.val := Nat.pos_of_ne_zero hsr0
    let sr_prev : Fin m := ⟨sr.val - 1, by omega⟩
    have hprev_ne : (sr_prev, lr) ≠ (sr, lr) := by
      intro h
      have : sr.val - 1 = sr.val := congrArg (fun x : Fin m × Fin k ↦ x.1.val) h
      omega
    have hrow : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := ℝ) mult i m)ᵀ (sr, lr) t =
          (if t = (sr_prev, lr) then ((m - sr.val : ℕ) : ℝ) else 0) -
          (if t = (sr, lr) then ((m - sr.val : ℕ) : ℝ) else 0) := by
      rintro ⟨t, c⟩
      simp only [Matrix.transpose_apply, replacementMatrix_apply, hsr0, and_false, ↓reduceIte,
        Prod.mk.injEq]
      by_cases ht_sr : t = sr
      · subst t
        have hne_prev : sr ≠ sr_prev := fun h ↦ hprev_ne (Prod.ext h.symm rfl)
        by_cases hcl : c = lr <;> simp [hsrpos, hne_prev, hcl]
      · have hsr_succ_iff : sr.val = t.val + 1 ↔ t = sr_prev :=
          ⟨fun h ↦ Fin.ext (by dsimp [sr_prev]; omega),
            fun h ↦ by subst t; dsimp [sr_prev]; omega⟩
        by_cases ht_prev : t = sr_prev
        · subst t
          have hsucc : sr.val = sr_prev.val + 1 := by dsimp [sr_prev]; omega
          have hw : m - 1 - sr_prev.val = m - sr.val := by dsimp [sr_prev]; omega
          by_cases hcl : c = lr <;> simp [ht_sr, hsucc, hw, hcl]
        · have hnot_succ : sr.val ≠ t.val + 1 := mt hsr_succ_iff.mp ht_prev
          simp [ht_sr, ht_prev, hnot_succ]
    have hexp : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := ℝ) mult i m)ᵀ (sr, lr) t * principalEigenvector mult i m t =
        (if t = (sr_prev, lr) then ((m - sr.val : ℕ) : ℝ) * principalEigenvector mult i m t
          else 0) -
        (if t = (sr, lr) then ((m - sr.val : ℕ) : ℝ) * principalEigenvector mult i m t
          else 0) := by
      intro t
      rw [hrow t]
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    exact principalEigenvector_block_recurrence mult i htau sr hsrpos lr

/-- Componentwise nonnegativity `0 ≤ principalEigenvector mult i m p` when `0 < m`,
`∀ j, 0 < mult j`, and `2 ≤ ∑ j, mult j`. -/
theorem principalEigenvector_nonneg (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hmult : ∀ j, 0 < mult j) (htau : 2 ≤ ∑ l : Fin k, mult l)
    (p : Fin m × Fin k) :
    0 ≤ principalEigenvector mult i m p := by
  rw [principalEigenvector_apply, topSegment_apply]
  refine mul_nonneg (div_nonneg (le_of_lt (fallingFactorial_num_pos p.1))
    (le_of_lt (fallingFactorial_denom_pos mult htau p.1))) (mul_nonneg ?_ ?_)
  · exact div_nonneg (Nat.cast_nonneg m) (le_of_lt (mul_sum_mult_sub_one_pos mult hm htau))
  · have h1 : (1 : ℝ) ≤ (mult p.2 : ℝ) := Nat.one_le_cast.mpr (hmult p.2)
    split_ifs <;> linarith

/-- Componentwise positivity characterization: `0 < principalEigenvector mult i m (s, j)` holds
automatically when `j ≠ i`, and holds at `j = i` iff `1 < mult i`. -/
theorem principalEigenvector_pos_iff (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hmult : ∀ j, 0 < mult j) (htau : 2 ≤ ∑ l : Fin k, mult l)
    (p : Fin m × Fin k) :
    0 < principalEigenvector mult i m p ↔ (p.2 = i → 1 < mult i) := by
  have hfac : 0 < (fallingFactorial ((m : ℝ) - 1) p.1.val /
      fallingFactorial ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 2) p.1.val) *
      ((m : ℝ) / ((m : ℝ) * (∑ l : Fin k, (mult l : ℝ)) - 1)) :=
    mul_pos (div_pos (fallingFactorial_num_pos p.1)
      (fallingFactorial_denom_pos mult htau p.1))
      (div_pos (Nat.cast_pos.mpr hm) (mul_sum_mult_sub_one_pos mult hm htau))
  rw [principalEigenvector_apply, topSegment_apply, ← mul_assoc, mul_pos_iff_of_pos_left hfac]
  by_cases hp : p.2 = i
  · subst hp
    simp only [↓reduceIte, sub_pos, forall_const]
    exact_mod_cast Iff.rfl
  · simp only [hp, ↓reduceIte, sub_zero, IsEmpty.forall_iff, iff_true]
    exact Nat.cast_pos.mpr (hmult p.2)

/-- Exact nondegeneracy equivalence (Section 4, lines 1377--1383): all `mk` components of the
principal eigenvector `v₁` are strictly positive if and only if `1 < mult i`. -/
theorem forall_principalEigenvector_pos_iff (mult : Fin k → ℕ) (i : Fin k)
    (hm : 0 < m) (hmult : ∀ j, 0 < mult j) (htau : 2 ≤ ∑ l : Fin k, mult l) :
    (∀ p : Fin m × Fin k, 0 < principalEigenvector mult i m p) ↔ 1 < mult i := by
  simp_rw [principalEigenvector_pos_iff mult i hm hmult htau]
  exact ⟨fun h ↦ h (⟨0, hm⟩, i) rfl, fun hi _ _ ↦ hi⟩

end PrincipalEigenvector

end Papers.arxiv_2308_03857
