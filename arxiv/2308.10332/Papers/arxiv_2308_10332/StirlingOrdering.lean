module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert S. Maier, "Boson Operator Ordering
   Identities from Generalized Stirling and Eulerian Numbers", arXiv:2308.10332,
   https://arxiv.org/abs/2308.10332, DOI: https://doi.org/10.1016/j.aam.2024.102678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Desingularized
public import PaperLib.Combinatorics.Enumerative.GeneralizedStirling
public import Papers.arxiv_2308_10332.Algebra
public import Papers.arxiv_2308_10332.StirlingClosedForms

/-!
# Boson Operator Ordering Identities from Generalized Stirling Numbers

Parametric boson operator normal-ordering and word-to-word expansion identities involving the
Hsu–Shiue generalized Stirling numbers $S_{n,k}(\alpha, \beta; r)$ from Robert S. Maier, *Boson
Operator Ordering Identities from Generalized Stirling and Eulerian Numbers* (`arXiv:2308.10332`),
proved under standard Lean axioms:

* Normal-ordering identities for powers of single-annihilator words $(x^L D x^R)^n$ in the
  balanced subalgebra $\tilde W_{\mathbb{C}}^{\mathrm{bal}} \subseteq \tilde W_{\mathbb{C}}$ and
  $({a^\dagger}^L a {a^\dagger}^R)^n$ in $W_{\mathbb{C}}$, together with Katriel's identities,
  degenerate falling-factorial normal orderings, the unsigned $r$-Lah normal-ordering triple, and
  the symmetrized word normal ordering.
* Four parametric word-to-word Stirling expansion identities in
  $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$, the inverse normal-ordering identity, and formal-adjoint
  duality under `adjointTilde`.
* Four excess-cleared word-to-word Stirling expansion identities in $W_{\mathbb{C}}$ for all
  $L, R, L', R' \in \mathbb{N}$ (together with the general shift-$E$ formulation and anti-normal
  ordering specialization).
* Excess-ordered split cases ($e \ge e'$, $e \le e'$, and $e = e'$), the finite-difference
  strided-factorial formula for $S_{n,k}(-e, -e'; R - R')$ (including a concrete counterexample to
  omitting the factor $(-e')^{-k}$ when $e' \neq 0$), and closed-form boson expansions for
  $({a^\dagger}^3 a)^n$, ${a^\dagger}^n ({a^\dagger}^2 a)^n$, and $({a^\dagger}^2 a a^\dagger)^n$.
* Desingularized Gauss hypergeometric normal ordering of $({a^\dagger}^3 a)^n$, three summation
  identities for $S_{n,k}(-2, 1; 0)$, and the $S_{n,k}(-2, 1; 1)$ expansion triple.
-/

public section

namespace Papers.arxiv_2308_10332

open Combinatorics Finset Hypergeometric Polynomial
open WeylAlgebra (ExtendedWeylAlgebra)

/-! ### 1. Normal ordering in $\tilde W_{\mathbb{C}}$ and $W_{\mathbb{C}}$ -/

section NormalOrdering

private lemma xPow_pow_mul_xPow_neg_pow (α : ℂ) (n : ℕ) : xPow α ^ n * xPow (-α) ^ n = 1 := by
  rw [xPow_pow, xPow_pow, xPow_mul_xPow, show (n : ℂ) * α + (n : ℂ) * (-α) = 0 by ring, xPow_zero]

private lemma toExtendedWeylComplex_adag_pow (m : ℕ) :
    toExtendedWeylComplex (adag ^ m) = xPow (m : ℂ) := by simp [xPow_pow]

private lemma toExtendedWeylComplex_word_pow (L R n : ℕ) :
    toExtendedWeylComplex ((adag ^ L * a * adag ^ R) ^ n) =
      (xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n := by simp [xPow_pow]

/-- Finite-difference formula expressing $\beta^k S_{n,k}(-e, \beta; r)$ as an alternating sum of
strided rising factorials over any characteristic-zero field. -/
theorem pow_mul_generalizedStirling_neg_eq_sum_strided {K : Type*} [Field K] [CharZero K]
    (e β r : K) (n k : ℕ) :
    β ^ k * generalizedStirling (-e) β r n k = ∑ j ∈ Finset.range (k + 1),
      (-1 : K) ^ (k - j) * risingStridedFactorial e (r + β * (j : K)) n /
        ((j.factorial : K) * ((k - j).factorial : K)) := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : K) ≠ 0)
  have hsc : β ^ k * generalizedStirling (-e) β r n k * (k.factorial : K) =
      scaledGeneralizedStirling (-e) β r n k := by rw [scaledGeneralizedStirling_def]; ring
  rw [hsc, scaledGeneralizedStirling_eq_sum_choose, sum_mul]; refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hchoose : (k.choose j : K) * (j.factorial : K) * ((k - j).factorial : K) =
      (k.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  rw [← risingStridedFactorial_eq_degenerateDescFactorial, add_comm (β * (j : K)) r]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))]
  rw [← hchoose]; ring

/-- Explicit strided rising-factorial summation formula for $S_{n,k}(-e, 1; r)$. -/
theorem generalizedStirling_neg_one_strided_eq_sum {K : Type*} [Field K] [CharZero K]
    (e r : K) (n k : ℕ) :
    generalizedStirling (-e) 1 r n k = ∑ j ∈ Finset.range (k + 1),
      (-1 : K) ^ (k - j) * risingStridedFactorial e (r + (j : K)) n /
        ((j.factorial : K) * ((k - j).factorial : K)) := by
  simpa using pow_mul_generalizedStirling_neg_eq_sum_strided e 1 r n k

/-- Normal-ordering identity in $\tilde W_{\mathbb{C}}$: for $e = L + R - 1$,
$(x^{-e})^n (x^L D x^R)^n = \sum_{k=0}^n S_{n,k}(-e, 1; R) x^k D^k$. -/
theorem normalOrdering_tilde (L R : ℂ) (n : ℕ) :
    let e := L + R - 1
    xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n =
      ∑ k ∈ Finset.range (n + 1), generalizedStirling (-e) 1 R n k • (xPow 1 ^ k * Dx ^ k) := by
  dsimp only; set e : ℂ := L + R - 1
  have hpoly := congrArg (Polynomial.aeval (xPow 1 * Dx + R • (1 : ExtendedWeylComplex)))
    (degenerateDescPochhammer_eq_sum_generalizedStirling (-e) (1 : ℂ) R n)
  rw [majorrole2a (-e) R n, show 1 - -e - R = L by dsimp [e]; ring, map_sum] at hpoly
  rw [hpoly]; refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    degenerateDescPochhammer_one_left, Polynomial.aeval_comp, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_sub_cancel_right, boole_tilde]

/-- Both sides of the extended normal-ordering identity lie in
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem normalOrdering_tilde_mem_balancedSubalgebraTilde (L R : ℂ) (n : ℕ) :
    let e := L + R - 1
    xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n ∈ balancedSubalgebraTilde ∧
      (∑ k ∈ Finset.range (n + 1),
        generalizedStirling (-e) 1 R n k • (xPow 1 ^ k * Dx ^ k)) ∈ balancedSubalgebraTilde := by
  dsimp only
  have hlhs : xPow (-(L + R - 1)) ^ n * (xPow L * Dx * xPow R) ^ n ∈ balancedSubalgebraTilde := by
    rw [show -(L + R - 1) = 1 - L - R by ring]
    exact powerfulLemma_mem_balancedSubalgebraTilde L R n
  exact ⟨hlhs, normalOrdering_tilde L R n ▸ hlhs⟩

/-- Normal-ordering identity in $W_{\mathbb{C}}$ for single-annihilator words ($1 \le L + R$). -/
theorem normalOrdering_weyl {L R : ℕ} (hLR : 1 ≤ L + R) (n : ℕ) :
    let e := L + R - 1
    (adag ^ L * a * adag ^ R) ^ n = (adag ^ e) ^ n *
      ∑ k ∈ Finset.range (n + 1),
        generalizedStirling (-(e : ℂ)) 1 (R : ℂ) n k • (adag ^ k * a ^ k) := by
  dsimp only; set e : ℕ := L + R - 1
  have he : (e : ℂ) = (L : ℂ) + (R : ℂ) - 1 := by
    have h := congrArg (Nat.cast (R := ℂ)) (show e + 1 = L + R by omega)
    push_cast at h; linear_combination h
  apply toExtendedWeylComplex_injective
  rw [toExtendedWeylComplex_word_pow, map_mul, map_pow, toExtendedWeylComplex_adag_pow, map_sum]
  have hnorm := congrArg (fun w ↦ xPow (e : ℂ) ^ n * w) (normalOrdering_tilde (L : ℂ) (R : ℂ) n)
  rw [← he, ← mul_assoc, xPow_pow_mul_xPow_neg_pow, one_mul] at hnorm
  rw [hnorm]; congr 1; exact sum_congr rfl fun k _ ↦ by simp

/-- Explicit double-sum normal-ordering identity in $W_{\mathbb{C}}$ for $1 \le L + R$. -/
theorem normalOrdering_weyl_eq_double_sum {L R : ℕ} (hLR : 1 ≤ L + R) (n : ℕ) :
    let e := L + R - 1
    (adag ^ L * a * adag ^ R) ^ n = (adag ^ e) ^ n * ∑ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ (k - j) * risingStridedFactorial (e : ℂ) ((R : ℂ) + (j : ℂ)) n /
          ((j.factorial : ℂ) * ((k - j).factorial : ℂ))) • (adag ^ k * a ^ k) := by
  dsimp only; rw [normalOrdering_weyl hLR n]; congr 1
  exact sum_congr rfl fun k _ ↦ by rw [generalizedStirling_neg_one_strided_eq_sum]

/-- Normal ordering of $(a^\dagger a)^n$ in $W_{\mathbb{C}}$ via $S_{n,k}(0, 1; 0)$. -/
theorem adag_mul_a_pow_eq_sum_generalizedStirling (n : ℕ) :
    (adag * a) ^ n =
      ∑ k ∈ Finset.range (n + 1), generalizedStirling (0 : ℂ) 1 0 n k • (adag ^ k * a ^ k) := by
  simpa using normalOrdering_weyl (L := 1) (R := 0) (by omega) n

/-- Katriel's normal-ordering identity for $(a^\dagger a)^n$ in $W_{\mathbb{C}}$. -/
theorem adag_mul_a_pow_eq_sum_stirlingSecond (n : ℕ) :
    (adag * a) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℂ) • (adag ^ k * a ^ k) := by
  rw [adag_mul_a_pow_eq_sum_generalizedStirling]
  exact sum_congr rfl fun k _ ↦ by rw [generalizedStirling_stirlingSecond]

/-- Normal ordering of $(a a^\dagger)^n$ in $W_{\mathbb{C}}$ via $S_{n,k}(0, 1; 1)$. -/
theorem a_mul_adag_pow_eq_sum_generalizedStirling (n : ℕ) :
    (a * adag) ^ n =
      ∑ k ∈ Finset.range (n + 1), generalizedStirling (0 : ℂ) 1 1 n k • (adag ^ k * a ^ k) := by
  simpa using normalOrdering_weyl (L := 0) (R := 1) (by omega) n

/-- Normal ordering of $(a a^\dagger)^n$ via shifted Stirling numbers of the second kind. -/
theorem a_mul_adag_pow_eq_sum_stirlingSecond (n : ℕ) :
    (a * adag) ^ n = ∑ k ∈ Finset.range (n + 1),
      (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) • (adag ^ k * a ^ k) := by
  rw [a_mul_adag_pow_eq_sum_generalizedStirling]
  exact sum_congr rfl fun k _ ↦ by rw [generalizedStirling_zero_one_one]

/-- Degenerate falling-factorial normal ordering of $(a^\dagger a)^{\underline{n}, \alpha}$. -/
theorem aeval_adag_mul_a_degenerateDescPochhammer (α : ℂ) (n : ℕ) :
    Polynomial.aeval (adag * a) (degenerateDescPochhammer ℂ α n) =
      ∑ k ∈ Finset.range (n + 1), generalizedStirling α 1 0 n k • (adag ^ k * a ^ k) := by
  have h := congrArg (Polynomial.aeval (adag * a))
    (degenerateDescPochhammer_eq_sum_generalizedStirling α (1 : ℂ) 0 n)
  rw [map_sum] at h; rw [h]; refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    degenerateDescPochhammer_one_left, map_zero, sub_zero, Polynomial.comp_X, boole_weyl]

/-- Degenerate falling-factorial normal ordering of $(a a^\dagger)^{\underline{n}, \alpha}$. -/
theorem aeval_a_mul_adag_degenerateDescPochhammer (α : ℂ) (n : ℕ) :
    Polynomial.aeval (a * adag) (degenerateDescPochhammer ℂ α n) =
      ∑ k ∈ Finset.range (n + 1), generalizedStirling α 1 1 n k • (adag ^ k * a ^ k) := by
  have h := congrArg (Polynomial.aeval (a * adag))
    (degenerateDescPochhammer_eq_sum_generalizedStirling α (1 : ℂ) 1 n)
  rw [map_sum] at h; rw [h]; refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    degenerateDescPochhammer_one_left, Polynomial.aeval_comp, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, one_smul, a_mul_adag,
    add_sub_cancel_right, boole_weyl]

/-- Unsigned $2$-Lah normal ordering of $(a {a^\dagger}^2)^n$ in $W_{\mathbb{C}}$. -/
theorem a_mul_adag_sq_pow_normalOrdering (n : ℕ) :
    (a * adag ^ 2) ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + 2)) • (adag ^ k * a ^ k) := by
  have h := normalOrdering_weyl (L := 0) (R := 2) (by omega) n; dsimp only at h
  simpa [generalizedStirling_neg_same_stride (1 : ℂ) 2] using h

/-- Unsigned $1$-Lah normal ordering of $(a^\dagger a a^\dagger)^n$ in $W_{\mathbb{C}}$. -/
theorem adag_mul_a_mul_adag_pow_normalOrdering (n : ℕ) :
    (adag * a * adag) ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + 1)) • (adag ^ k * a ^ k) := by
  have h := normalOrdering_weyl (L := 1) (R := 1) (by omega) n; dsimp only at h
  simpa [generalizedStirling_neg_same_stride (1 : ℂ) 1] using h

/-- Unsigned $1$-Lah normal ordering of ${a^\dagger}^n a^n {a^\dagger}^n$ in $W_{\mathbb{C}}$. -/
theorem adag_pow_mul_a_pow_mul_adag_pow_normalOrdering (n : ℕ) :
    adag ^ n * a ^ n * adag ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + 1)) • (adag ^ k * a ^ k) := by
  rw [← taitToscanoViskov_weyl, adag_mul_a_mul_adag_pow_normalOrdering]

/-- Unsigned Lah normal ordering of $({a^\dagger}^2 a)^n$ in $W_{\mathbb{C}}$. -/
theorem adag_sq_mul_a_pow_normalOrdering (n : ℕ) :
    (adag ^ 2 * a) ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval (k : ℂ)) • (adag ^ k * a ^ k) := by
  have h := normalOrdering_weyl (L := 2) (R := 0) (by omega) n; dsimp only at h
  simp only [pow_zero, mul_one, show 2 + 0 - 1 = 1 by rfl, pow_one, Nat.cast_one,
    Nat.cast_zero] at h
  rw [h]; congr 1; exact sum_congr rfl fun k _ ↦ by rw [generalizedStirling_neg_one_one_zero]

/-- Symmetrized single-annihilator normal ordering in $W_{\mathbb{C}}$ ($1 \le L + R$). -/
theorem symmetrized_normalOrdering_weyl {L R : ℕ} (hLR : 1 ≤ L + R) (n : ℕ) :
    (adag ^ L * a * adag ^ R + adag ^ R * a * adag ^ L) ^ n = (adag ^ (L + R - 1)) ^ n *
      ∑ k ∈ Finset.range (n + 1),
        ((2 : ℂ) ^ k * generalizedStirling (2 - 2 * (L : ℂ) - 2 * (R : ℂ)) 2 ((L : ℂ) + R) n k) •
          (adag ^ k * a ^ k) := by
  apply toExtendedWeylComplex_injective
  have he : ((L + R - 1 : ℕ) : ℂ) = (L : ℂ) + (R : ℂ) - 1 := by
    have h := congrArg (Nat.cast (R := ℂ)) (show (L + R - 1) + 1 = L + R by omega)
    push_cast at h; linear_combination h
  set s : ℂ := ((L : ℂ) + (R : ℂ)) / 2; set e : ℂ := (L : ℂ) + (R : ℂ) - 1
  have hs_e : s + s - 1 = e := by dsimp [s, e]; ring
  rw [map_pow, map_add, show adag ^ L * a * adag ^ R = (adag ^ L * a * adag ^ R) ^ 1 by simp,
    show adag ^ R * a * adag ^ L = (adag ^ R * a * adag ^ L) ^ 1 by simp,
    toExtendedWeylComplex_word_pow, toExtendedWeylComplex_word_pow, pow_one, pow_one,
    otherPair_tilde, _root_.smul_pow, map_mul, map_pow, toExtendedWeylComplex_adag_pow, he,
    map_sum]
  have hnorm := congrArg (fun w ↦ (2 : ℂ) ^ n • (xPow e ^ n * w)) (normalOrdering_tilde s s n)
  rw [hs_e, ← mul_assoc, xPow_pow_mul_xPow_neg_pow, one_mul, mul_sum, smul_sum] at hnorm
  rw [hnorm, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hhom := generalizedStirling_homogeneity (2 : ℂ) (-e) 1 s n k
  rw [show (2 : ℂ) * (-e) = 2 - 2 * (L : ℂ) - 2 * (R : ℂ) by dsimp [e]; ring,
    show (2 : ℂ) * 1 = 2 by ring, show (2 : ℂ) * s = (L : ℂ) + (R : ℂ) by dsimp [s]; ring] at hhom
  have h2 : (2 : ℂ) ^ n * generalizedStirling (-e) 1 s n k =
      (2 : ℂ) ^ k * generalizedStirling (2 - 2 * (L : ℂ) - 2 * (R : ℂ)) 2 ((L : ℂ) + R) n k := by
    rw [hhom, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
  simp only [map_smul, map_mul, map_pow, toExtendedWeylComplex_adag, toExtendedWeylComplex_a,
    mul_smul_comm, smul_smul, h2]

end NormalOrdering

/-! ### 2. Parametric Stirling expansions in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ and adjoint -/

section ExtendedWeylExpansions

private lemma neg_one_pow_mul_pow_eq_sub {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ k := by
  calc (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k)
      = (-1 : ℂ) ^ (n - k + k) * (-1 : ℂ) ^ (n - k) := by rw [Nat.sub_add_cancel hkn]
    _ = ((-1 : ℂ) * (-1 : ℂ)) ^ (n - k) * (-1 : ℂ) ^ k := by
        rw [pow_add, mul_right_comm, ← mul_pow]
    _ = (-1 : ℂ) ^ k := by norm_num

/-- Inverse normal-ordering identity in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ expanding $x^n D^n$
in balanced powers $(x^{1 - L' - R'})^k (x^{L'} D x^{R'})^k$. -/
theorem inverseNormalOrdering_tilde (L' R' : ℂ) (n : ℕ) :
    xPow 1 ^ n * Dx ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling 1 (1 - L' - R') (-R') n k •
        (xPow (1 - L' - R') ^ k * (xPow L' * Dx * xPow R') ^ k) := by
  symm
  have hterm : ∀ k ∈ Finset.range (n + 1),
      generalizedStirling 1 (1 - L' - R') (-R') n k •
        (xPow (1 - L' - R') ^ k * (xPow L' * Dx * xPow R') ^ k) =
      ∑ j ∈ Finset.range (n + 1), (generalizedStirling 1 (1 - L' - R') (-R') n k *
        generalizedStirling (1 - L' - R') 1 R' k j) • (xPow 1 ^ j * Dx ^ j) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hnorm := normalOrdering_tilde L' R' k; dsimp only at hnorm
    rw [show -(L' + R' - 1) = 1 - L' - R' by ring] at hnorm; rw [hnorm, smul_sum]
    rw [← sum_subset (range_mono (Nat.succ_le_succ hkn)) fun j hj hnot ↦ by
      rw [generalizedStirling_eq_zero_of_lt (1 - L' - R') 1 R'
        (by simp only [mem_range] at hj hnot; omega), mul_zero, zero_smul]]
    exact sum_congr rfl fun j _ ↦ by rw [smul_smul]
  rw [sum_congr rfl hterm, sum_comm]
  have hinner : ∀ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (generalizedStirling 1 (1 - L' - R') (-R') n k *
        generalizedStirling (1 - L' - R') 1 R' k j) • (xPow 1 ^ j * Dx ^ j) =
      (if n = j then (1 : ℂ) else 0) • (xPow 1 ^ j * Dx ^ j) := fun j _ ↦ by
    have hinv := generalizedStirling_mul_inv (1 : ℂ) (1 - L' - R') (-R') n j
    rw [neg_neg] at hinv; rw [← sum_smul, hinv]
  rw [sum_congr rfl hinner, sum_eq_single n]
  · simp
  · intro j _ hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_smul]
  · simp

/-- Parametric Stirling expansion in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ in terms of
$1 - L - R$ and $1 - L' - R'$. -/
theorem stirlingExpansion_tilde_intro (L R L' R' : ℂ) (n : ℕ) :
    xPow (1 - L - R) ^ n * (xPow L * Dx * xPow R) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (1 - L - R) (1 - L' - R') (R - R') n k •
        (xPow (1 - L' - R') ^ k * (xPow L' * Dx * xPow R') ^ k) := by
  have hnorm := normalOrdering_tilde L R n; dsimp only at hnorm
  rw [show -(L + R - 1) = 1 - L - R by ring] at hnorm; rw [hnorm]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      generalizedStirling (1 - L - R) 1 R n j • (xPow 1 ^ j * Dx ^ j) =
      ∑ k ∈ Finset.range (n + 1), (generalizedStirling (1 - L - R) 1 R n j *
        generalizedStirling 1 (1 - L' - R') (-R') j k) •
          (xPow (1 - L' - R') ^ k * (xPow L' * Dx * xPow R') ^ k) := fun j hj ↦ by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [inverseNormalOrdering_tilde L' R' j, smul_sum,
      ← sum_subset (range_mono (Nat.succ_le_succ hjn)) fun k _ hnot ↦ by
        rw [generalizedStirling_eq_zero_of_lt 1 (1 - L' - R') (-R')
          (by simp only [mem_range] at hnot; omega), mul_zero, zero_smul]]
    exact sum_congr rfl fun k _ ↦ by rw [smul_smul]
  rw [sum_congr rfl hterm, sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_smul, generalizedStirling_mul_matrix, ← sub_eq_add_neg R R']

/-- First Stirling expansion in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ (left to left). -/
theorem stirlingExpansion_tilde_left_left (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-e) (-e') (R - R') n k •
        (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ k) := by
  dsimp only
  simpa only [show -(L + R - 1) = 1 - L - R by ring, show -(L' + R' - 1) = 1 - L' - R' by ring]
    using stirlingExpansion_tilde_intro L R L' R' n

/-- Second Stirling expansion in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ (left to right). -/
theorem stirlingExpansion_tilde_left_right (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-e) e' (R + L' - 1) n k •
        ((xPow L' * Dx * xPow R') ^ k * xPow (-e') ^ k) := by
  dsimp only; have h := stirlingExpansion_tilde_left_left L R (1 - R') (1 - L') n
  dsimp only at h; rw [h]; refine sum_congr rfl fun k _ ↦ ?_
  have hp := powerfulLemma (1 - R') (1 - L') k
  rw [show 1 - (1 - R') - (1 - L') = L' + R' - 1 by ring,
    show (1 - R') + (1 - L') - 1 = -(L' + R' - 1) by ring,
    show 1 - (1 - L') = L' by ring, show 1 - (1 - R') = R' by ring] at hp
  rw [show -(1 - R' + (1 - L') - 1) = L' + R' - 1 by ring, hp,
    show R - (1 - L') = R + L' - 1 by ring]

/-- Third Stirling expansion in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ (right to left). -/
theorem stirlingExpansion_tilde_right_left (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    (xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling e (-e') (1 - L - R') n k •
        (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ k) := by
  dsimp only; have hp := (powerfulLemma (1 - R) (1 - L) n).symm
  rw [show 1 - (1 - R) - (1 - L) = L + R - 1 by ring,
    show (1 - R) + (1 - L) - 1 = -(L + R - 1) by ring,
    show 1 - (1 - L) = L by ring, show 1 - (1 - R) = R by ring] at hp
  rw [hp]; have h := stirlingExpansion_tilde_left_left (1 - R) (1 - L) L' R' n; dsimp only at h
  simpa only [show -((1 - R) + (1 - L) - 1) = L + R - 1 by ring] using h

/-- Fourth Stirling expansion in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ (right to right). -/
theorem stirlingExpansion_tilde_right_right (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    (xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling e e' (L' - L) n k •
        ((xPow L' * Dx * xPow R') ^ k * xPow (-e') ^ k) := by
  dsimp only; have hp := (powerfulLemma (1 - R) (1 - L) n).symm
  rw [show 1 - (1 - R) - (1 - L) = L + R - 1 by ring,
    show (1 - R) + (1 - L) - 1 = -(L + R - 1) by ring,
    show 1 - (1 - L) = L by ring, show 1 - (1 - R) = R by ring] at hp
  rw [hp]; have h := stirlingExpansion_tilde_left_right (1 - R) (1 - L) L' R' n; dsimp only at h
  simpa only [show -((1 - R) + (1 - L) - 1) = L + R - 1 by ring,
    show (1 - L) + L' - 1 = L' - L by ring] using h

/-- Left- and right-balanced word powers both lie in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem stirlingExpansion_tilde_mem_balancedSubalgebraTilde (L R : ℂ) (n : ℕ) :
    let e := L + R - 1
    xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n ∈ balancedSubalgebraTilde ∧
      (xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n ∈ balancedSubalgebraTilde := by
  dsimp only; refine ⟨(normalOrdering_tilde_mem_balancedSubalgebraTilde L R n).1, ?_⟩
  have hp := powerfulLemma (1 - R) (1 - L) n
  rw [show (1 - R) + (1 - L) - 1 = -(L + R - 1) by ring] at hp
  have hmem := powerfulLemma_mem_balancedSubalgebraTilde (1 - R) (1 - L) n
  rwa [hp, show 1 - (1 - L) = L by ring, show 1 - (1 - R) = R by ring] at hmem

/-- Formal adjoint duality relating the first and fourth extended Stirling expansions up to
$(L, R, L', R') \leftrightarrow (R, L, R', L')$. -/
theorem adjointTilde_stirlingExpansion_left_left_iff_right_right (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    (adjointTilde (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      adjointTilde (∑ k ∈ Finset.range (n + 1),
        generalizedStirling (-e) (-e') (R - R') n k •
          (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ k))) ↔
    ((xPow R * Dx * xPow L) ^ n * xPow (-(R + L - 1)) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (R + L - 1) (R' + L' - 1) (R' - R) n k •
        ((xPow R' * Dx * xPow L') ^ k * xPow (-(R' + L' - 1)) ^ k)) := by
  dsimp only; set e : ℂ := L + R - 1; set e' : ℂ := L' + R' - 1
  have hlhs : adjointTilde (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      (-1 : ℂ) ^ n • ((xPow R * Dx * xPow L) ^ n * xPow (-(R + L - 1)) ^ n) := by
    rw [adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow, adjointTilde_pow,
      adjointTilde_xPow, smul_mul_assoc, show R + L - 1 = e by dsimp [e]; ring]
  have hrhs : adjointTilde (∑ k ∈ Finset.range (n + 1),
        generalizedStirling (-e) (-e') (R - R') n k •
          (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ k)) =
      (-1 : ℂ) ^ n • ∑ k ∈ Finset.range (n + 1),
        generalizedStirling (R + L - 1) (R' + L' - 1) (R' - R) n k •
          ((xPow R' * Dx * xPow L') ^ k * xPow (-(R' + L' - 1)) ^ k) := by
    rw [map_sum, smul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hhom := generalizedStirling_homogeneity (-1 : ℂ) (-e) (-e') (R - R') n k
    rw [show (-1 : ℂ) * (-e) = R + L - 1 by dsimp [e]; ring,
      show (-1 : ℂ) * (-e') = R' + L' - 1 by dsimp [e']; ring,
      show (-1 : ℂ) * (R - R') = R' - R by ring] at hhom
    rw [map_smul, adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow, adjointTilde_pow,
      adjointTilde_xPow, smul_mul_assoc, smul_smul, smul_smul, hhom,
      show -(R' + L' - 1) = -e' by dsimp [e']; ring]
    congr 1; linear_combination
      -generalizedStirling (-e) (-e') (R - R') n k * neg_one_pow_mul_pow_eq_sub hkn
  rw [hlhs, hrhs]; have hunit : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hunit] using
      (congrArg (fun w ↦ ((-1 : ℂ) ^ n)⁻¹ • w) h), fun h ↦ by rw [h]⟩

/-- Formal adjoint duality relating the second and third extended Stirling expansions up to
$(L, R, L', R') \leftrightarrow (R, L, R', L')$. -/
theorem adjointTilde_stirlingExpansion_left_right_iff_right_left (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    (adjointTilde (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      adjointTilde (∑ k ∈ Finset.range (n + 1),
        generalizedStirling (-e) e' (R + L' - 1) n k •
          ((xPow L' * Dx * xPow R') ^ k * xPow (-e') ^ k))) ↔
    ((xPow R * Dx * xPow L) ^ n * xPow (-(R + L - 1)) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (R + L - 1) (-(R' + L' - 1)) (1 - R - L') n k •
        (xPow (-(R' + L' - 1)) ^ k * (xPow R' * Dx * xPow L') ^ k)) := by
  dsimp only; set e : ℂ := L + R - 1; set e' : ℂ := L' + R' - 1
  have hlhs : adjointTilde (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      (-1 : ℂ) ^ n • ((xPow R * Dx * xPow L) ^ n * xPow (-(R + L - 1)) ^ n) := by
    rw [adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow, adjointTilde_pow,
      adjointTilde_xPow, smul_mul_assoc, show R + L - 1 = e by dsimp [e]; ring]
  have hrhs : adjointTilde (∑ k ∈ Finset.range (n + 1),
        generalizedStirling (-e) e' (R + L' - 1) n k •
          ((xPow L' * Dx * xPow R') ^ k * xPow (-e') ^ k)) =
      (-1 : ℂ) ^ n • ∑ k ∈ Finset.range (n + 1),
        generalizedStirling (R + L - 1) (-(R' + L' - 1)) (1 - R - L') n k •
          (xPow (-(R' + L' - 1)) ^ k * (xPow R' * Dx * xPow L') ^ k) := by
    rw [map_sum, smul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hhom := generalizedStirling_homogeneity (-1 : ℂ) (-e) e' (R + L' - 1) n k
    rw [show (-1 : ℂ) * (-e) = R + L - 1 by dsimp [e]; ring,
      show (-1 : ℂ) * e' = -(R' + L' - 1) by dsimp [e']; ring,
      show (-1 : ℂ) * (R + L' - 1) = 1 - R - L' by ring] at hhom
    rw [map_smul, adjointTilde_mul, adjointTilde_pow, adjointTilde_xPow,
      adjointTilde_xPow_mul_Dx_mul_xPow_pow, mul_smul_comm, smul_smul, smul_smul, hhom,
      show -(R' + L' - 1) = -e' by dsimp [e']; ring]
    congr 1; linear_combination
      -generalizedStirling (-e) e' (R + L' - 1) n k * neg_one_pow_mul_pow_eq_sub hkn
  rw [hlhs, hrhs]; have hunit : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hunit] using
      (congrArg (fun w ↦ ((-1 : ℂ) ^ n)⁻¹ • w) h), fun h ↦ by rw [h]⟩

end ExtendedWeylExpansions

/-! ### 3. Parametric Stirling word-to-word expansions in $W_{\mathbb{C}}$ -/

section WeylExpansions

private lemma xPow_pow_mul_neg_pow_eq_toExtended {E e' : ℤ} (hE : 0 ≤ E) (hEe' : 0 ≤ E - e')
    {n k : ℕ} (hkn : k ≤ n) : xPow (E : ℂ) ^ n * xPow (-(e' : ℂ)) ^ k =
      toExtendedWeylComplex ((adag ^ E.toNat) ^ (n - k) * (adag ^ (E - e').toNat) ^ k) := by
  have hEc : ((E.toNat : ℕ) : ℂ) = (E : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hE
  have hEe'c : (((E - e').toNat : ℕ) : ℂ) = (E : ℂ) - (e' : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hEe'
  have hn : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := by
    have h := congrArg (Nat.cast (R := ℂ)) (Nat.sub_add_cancel hkn)
    push_cast at h; linear_combination h
  rw [map_mul, ← pow_mul, ← pow_mul, toExtendedWeylComplex_adag_pow,
    toExtendedWeylComplex_adag_pow, Nat.cast_mul, Nat.cast_mul, hEc, hEe'c, hn,
    xPow_pow, xPow_pow, xPow_mul_xPow, xPow_mul_xPow]; congr 1; ring

private lemma xPow_neg_pow_mul_pow_eq_toExtended {E e' : ℤ} (hE : 0 ≤ E) (hEe' : 0 ≤ E - e')
    {n k : ℕ} (hkn : k ≤ n) : xPow (-(e' : ℂ)) ^ k * xPow (E : ℂ) ^ n =
      toExtendedWeylComplex ((adag ^ (E - e').toNat) ^ k * (adag ^ E.toNat) ^ (n - k)) := by
  have hEc : ((E.toNat : ℕ) : ℂ) = (E : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hE
  have hEe'c : (((E - e').toNat : ℕ) : ℂ) = (E : ℂ) - (e' : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hEe'
  have hn : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := by
    have h := congrArg (Nat.cast (R := ℂ)) (Nat.sub_add_cancel hkn)
    push_cast at h; linear_combination h
  rw [map_mul, ← pow_mul, ← pow_mul, toExtendedWeylComplex_adag_pow,
    toExtendedWeylComplex_adag_pow, Nat.cast_mul, Nat.cast_mul, hEc, hEe'c, hn,
    xPow_pow, xPow_pow, xPow_mul_xPow, xPow_mul_xPow]; congr 1; ring

/-- Parametric Stirling expansion in $W_{\mathbb{C}}$ with an arbitrary shift $E \in \mathbb{N}$
clearing negative creation exponents ($L + R \le E + 1$ and $L' + R' \le E + 1$). -/
theorem stirlingExpansion_weyl_of_le {L R L' R' E : ℕ} (hLR : L + R ≤ E + 1)
    (hLR' : L' + R' ≤ E + 1) (n : ℕ) :
    (adag ^ (E + 1 - L - R)) ^ n * (adag ^ L * a * adag ^ R) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (1 - (L : ℂ) - R) (1 - (L' : ℂ) - R') ((R : ℂ) - R') n k •
        ((adag ^ E) ^ (n - k) * (adag ^ (E + 1 - L' - R')) ^ k *
          (adag ^ L' * a * adag ^ R') ^ k) := by
  have hc1 : ((E + 1 - L - R : ℕ) : ℂ) = (E : ℂ) + (1 - (L : ℂ) - R) := by
    have h := congrArg (Nat.cast (R := ℂ)) (show (E + 1 - L - R) + L + R = E + 1 by omega)
    push_cast at h; linear_combination h
  set e' : ℤ := (L' : ℤ) + R' - 1
  have he' : -(e' : ℂ) = 1 - (L' : ℂ) - R' := by dsimp [e']; push_cast; ring
  apply toExtendedWeylComplex_injective
  rw [← pow_mul, map_mul, toExtendedWeylComplex_adag_pow, Nat.cast_mul,
    toExtendedWeylComplex_word_pow, map_sum]
  have hexp := congrArg (fun w ↦ xPow (E : ℂ) ^ n * w)
    (stirlingExpansion_tilde_intro (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n)
  have hlhs : xPow ((E + 1 - L - R : ℕ) * (n : ℂ)) =
      xPow (E : ℂ) ^ n * xPow (1 - (L : ℂ) - R) ^ n := by
    rw [hc1, xPow_pow, xPow_pow, xPow_mul_xPow]; congr 1; ring
  rw [hlhs, mul_assoc, hexp, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hpow := xPow_pow_mul_neg_pow_eq_toExtended (E := (E : ℤ)) (e' := e') (by omega)
    (by dsimp [e']; omega) (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [he', Int.cast_natCast, Int.toNat_natCast,
    show ((E : ℤ) - e').toNat = E + 1 - L' - R' by dsimp [e']; omega] at hpow
  rw [mul_smul_comm, ← mul_assoc, hpow, ← toExtendedWeylComplex_word_pow, ← map_mul, ← map_smul]

/-- First excess-cleared Stirling expansion in $W_{\mathbb{C}}$ with $E_L = \max(e, e', 0)$. -/
theorem stirlingExpansion_weyl_left_left (L R L' R' n : ℕ) :
    let e : ℤ := (L : ℤ) + R - 1; let e' : ℤ := (L' : ℤ) + R' - 1; let EL : ℤ := max e (max e' 0)
    (adag ^ (EL - e).toNat) ^ n * (adag ^ L * a * adag ^ R) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-(e : ℂ)) (-(e' : ℂ)) ((R : ℂ) - R') n k •
        ((adag ^ EL.toNat) ^ (n - k) * (adag ^ (EL - e').toNat) ^ k *
          (adag ^ L' * a * adag ^ R') ^ k) := by
  dsimp only; set e : ℤ := (L : ℤ) + R - 1; set e' : ℤ := (L' : ℤ) + R' - 1
  set EL : ℤ := max e (max e' 0)
  have h := stirlingExpansion_weyl_of_le (L := L) (R := R) (L' := L') (R' := R') (E := EL.toNat)
    (by omega) (by omega) n
  have he : -((e : ℤ) : ℂ) = 1 - (L : ℂ) - R := by dsimp [e]; push_cast; ring
  have he' : -((e' : ℤ) : ℂ) = 1 - (L' : ℂ) - R' := by dsimp [e']; push_cast; ring
  rwa [show EL.toNat + 1 - L - R = (EL - e).toNat by omega,
    show EL.toNat + 1 - L' - R' = (EL - e').toNat by omega, ← he, ← he'] at h

/-- Second excess-cleared Stirling expansion in $W_{\mathbb{C}}$ with $E_L = \max(e, 0)$ and
$E_R = \max(e', 0)$. -/
theorem stirlingExpansion_weyl_left_right (L R L' R' n : ℕ) :
    let e : ℤ := (L : ℤ) + R - 1; let e' : ℤ := (L' : ℤ) + R' - 1
    let EL : ℤ := max e 0; let ER : ℤ := max e' 0
    (adag ^ (EL - e).toNat) ^ n * (adag ^ L * a * adag ^ R) ^ n * (adag ^ ER.toNat) ^ n =
      ∑ k ∈ Finset.range (n + 1), generalizedStirling (-(e : ℂ)) (e' : ℂ) ((R : ℂ) + L' - 1) n k •
        ((adag ^ EL.toNat) ^ n * (adag ^ L' * a * adag ^ R') ^ k *
          (adag ^ (ER - e').toNat) ^ k * (adag ^ ER.toNat) ^ (n - k)) := by
  dsimp only; set e : ℤ := (L : ℤ) + R - 1; set e' : ℤ := (L' : ℤ) + R' - 1
  set EL : ℤ := max e 0; set ER : ℤ := max e' 0
  have he : (e : ℂ) = (L : ℂ) + R - 1 := by dsimp [e]; push_cast; ring
  have he' : (e' : ℂ) = (L' : ℂ) + R' - 1 := by dsimp [e']; push_cast; ring
  have hEL : ((EL.toNat : ℕ) : ℂ) = (EL : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hER : ((ER.toNat : ℕ) : ℂ) = (ER : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hELe : (((EL - e).toNat : ℕ) : ℂ) = (EL : ℂ) - (e : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  apply toExtendedWeylComplex_injective
  rw [← pow_mul adag (EL - e).toNat, ← pow_mul adag ER.toNat, map_mul, map_mul,
    toExtendedWeylComplex_adag_pow, toExtendedWeylComplex_adag_pow,
    toExtendedWeylComplex_word_pow, Nat.cast_mul, Nat.cast_mul, hELe, hER, map_sum]
  have hexp := congrArg (fun w ↦ xPow (EL : ℂ) ^ n * w * xPow (ER : ℂ) ^ n)
    (stirlingExpansion_tilde_left_right (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n)
  rw [← he, ← he'] at hexp
  have h1 : xPow (((EL : ℂ) - (e : ℂ)) * (n : ℂ)) = xPow (EL : ℂ) ^ n * xPow (-(e : ℂ)) ^ n := by
    rw [xPow_pow, xPow_pow, xPow_mul_xPow]; congr 1; ring
  have h2 : xPow ((ER : ℂ) * (n : ℂ)) = xPow (ER : ℂ) ^ n := by rw [xPow_pow]; congr 1; ring
  have hELp : xPow (EL : ℂ) ^ n = toExtendedWeylComplex ((adag ^ EL.toNat) ^ n) := by
    rw [← pow_mul, toExtendedWeylComplex_adag_pow, Nat.cast_mul, hEL, xPow_pow]; congr 1; ring
  rw [h1, h2, mul_assoc (xPow (EL : ℂ) ^ n), hexp, mul_sum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul]; congr 1
  rw [mul_assoc, mul_assoc, xPow_neg_pow_mul_pow_eq_toExtended (E := ER) (e' := e')
    (by omega) (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hk)), hELp,
    ← toExtendedWeylComplex_word_pow]; simp only [map_mul, mul_assoc]

/-- Third excess-cleared Stirling expansion in $W_{\mathbb{C}}$ with $E_L = \max(e', 0)$ and
$E_R = \max(e, 0)$. -/
theorem stirlingExpansion_weyl_right_left (L R L' R' n : ℕ) :
    let e : ℤ := (L : ℤ) + R - 1; let e' : ℤ := (L' : ℤ) + R' - 1
    let EL : ℤ := max e' 0; let ER : ℤ := max e 0
    (adag ^ EL.toNat) ^ n * (adag ^ L * a * adag ^ R) ^ n * (adag ^ (ER - e).toNat) ^ n =
      ∑ k ∈ Finset.range (n + 1), generalizedStirling (e : ℂ) (-(e' : ℂ)) (1 - (L : ℂ) - R') n k •
        ((adag ^ EL.toNat) ^ (n - k) * (adag ^ (EL - e').toNat) ^ k *
          (adag ^ L' * a * adag ^ R') ^ k * (adag ^ ER.toNat) ^ n) := by
  dsimp only; set e : ℤ := (L : ℤ) + R - 1; set e' : ℤ := (L' : ℤ) + R' - 1
  set EL : ℤ := max e' 0; set ER : ℤ := max e 0
  have he : (e : ℂ) = (L : ℂ) + R - 1 := by dsimp [e]; push_cast; ring
  have he' : (e' : ℂ) = (L' : ℂ) + R' - 1 := by dsimp [e']; push_cast; ring
  have hEL : ((EL.toNat : ℕ) : ℂ) = (EL : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hER : ((ER.toNat : ℕ) : ℂ) = (ER : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hERe : (((ER - e).toNat : ℕ) : ℂ) = (ER : ℂ) - (e : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  apply toExtendedWeylComplex_injective
  rw [← pow_mul adag EL.toNat, ← pow_mul adag (ER - e).toNat, map_mul, map_mul,
    toExtendedWeylComplex_adag_pow, toExtendedWeylComplex_adag_pow,
    toExtendedWeylComplex_word_pow, Nat.cast_mul, Nat.cast_mul, hEL, hERe, map_sum]
  have hexp := congrArg (fun w ↦ xPow (EL : ℂ) ^ n * w * xPow (ER : ℂ) ^ n)
    (stirlingExpansion_tilde_right_left (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n)
  rw [← he, ← he'] at hexp
  have h1 : xPow ((EL : ℂ) * (n : ℂ)) = xPow (EL : ℂ) ^ n := by rw [xPow_pow]; congr 1; ring
  have h2 : xPow (((ER : ℂ) - (e : ℂ)) * (n : ℂ)) = xPow (-(e : ℂ)) ^ n * xPow (ER : ℂ) ^ n := by
    rw [xPow_pow, xPow_pow, xPow_mul_xPow]; congr 1; ring
  have hERp : xPow (ER : ℂ) ^ n = toExtendedWeylComplex ((adag ^ ER.toNat) ^ n) := by
    rw [← pow_mul, toExtendedWeylComplex_adag_pow, Nat.cast_mul, hER, xPow_pow]; congr 1; ring
  rw [show xPow ((EL : ℂ) * (n : ℂ)) * (xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n *
      xPow (((ER : ℂ) - (e : ℂ)) * (n : ℂ)) = xPow (EL : ℂ) ^ n *
        ((xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n * xPow (-(e : ℂ)) ^ n) * xPow (ER : ℂ) ^ n
      by simp only [h1, h2, mul_assoc], hexp, mul_sum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul]; congr 1
  rw [← mul_assoc (xPow (EL : ℂ) ^ n), xPow_pow_mul_neg_pow_eq_toExtended (E := EL) (e' := e')
    (by omega) (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hk)), hERp,
    ← toExtendedWeylComplex_word_pow]; simp only [map_mul, mul_assoc]

/-- Fourth excess-cleared Stirling expansion in $W_{\mathbb{C}}$ with $E_R = \max(e, e', 0)$. -/
theorem stirlingExpansion_weyl_right_right (L R L' R' n : ℕ) :
    let e : ℤ := (L : ℤ) + R - 1; let e' : ℤ := (L' : ℤ) + R' - 1; let ER : ℤ := max e (max e' 0)
    (adag ^ L * a * adag ^ R) ^ n * (adag ^ (ER - e).toNat) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (e : ℂ) (e' : ℂ) ((L' : ℂ) - L) n k •
        ((adag ^ L' * a * adag ^ R') ^ k * (adag ^ (ER - e').toNat) ^ k *
          (adag ^ ER.toNat) ^ (n - k)) := by
  dsimp only; set e : ℤ := (L : ℤ) + R - 1; set e' : ℤ := (L' : ℤ) + R' - 1
  set ER : ℤ := max e (max e' 0)
  have he : (e : ℂ) = (L : ℂ) + R - 1 := by dsimp [e]; push_cast; ring
  have he' : (e' : ℂ) = (L' : ℂ) + R' - 1 := by dsimp [e']; push_cast; ring
  have hERe : (((ER - e).toNat : ℕ) : ℂ) = (ER : ℂ) - (e : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  apply toExtendedWeylComplex_injective
  rw [← pow_mul adag (ER - e).toNat, map_mul, toExtendedWeylComplex_word_pow,
    toExtendedWeylComplex_adag_pow, Nat.cast_mul, hERe, map_sum]
  have hexp := congrArg (fun w ↦ w * xPow (ER : ℂ) ^ n)
    (stirlingExpansion_tilde_right_right (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n)
  rw [← he, ← he'] at hexp
  have h2 : xPow (((ER : ℂ) - (e : ℂ)) * (n : ℂ)) = xPow (-(e : ℂ)) ^ n * xPow (ER : ℂ) ^ n := by
    rw [xPow_pow, xPow_pow, xPow_mul_xPow]; congr 1; ring
  rw [h2, ← mul_assoc, hexp, sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
  rw [smul_mul_assoc, map_smul]; congr 1
  rw [mul_assoc, xPow_neg_pow_mul_pow_eq_toExtended (E := ER) (e' := e')
    (by omega) (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hk)),
    ← toExtendedWeylComplex_word_pow]; simp only [map_mul, mul_assoc]

/-- Anti-normal ordering in $W_{\mathbb{C}}$ at $(L', R') = (0, 0)$ ($1 \le L + R$). -/
theorem antiNormalOrdering_weyl {L R : ℕ} (hLR : 1 ≤ L + R) (n : ℕ) :
    let e := L + R - 1
    (adag ^ L * a * adag ^ R) ^ n = (∑ k ∈ Finset.range (n + 1),
      generalizedStirling (e : ℂ) (-1) (-(L : ℂ)) n k • (a ^ k * adag ^ k)) * (adag ^ e) ^ n := by
  dsimp only; have h := stirlingExpansion_weyl_right_right L R 0 0 n
  dsimp only at h; simp only [Nat.cast_zero] at h
  set M : ℤ := max ((L : ℤ) + R - 1) (max ((0 : ℤ) + 0 - 1) 0)
  rw [show (M - ((L : ℤ) + R - 1)).toNat = 0 by omega, pow_zero, one_pow, mul_one,
    show M.toNat = L + R - 1 by omega, show (M - ((0 : ℤ) + 0 - 1)).toNat = L + R by omega] at h
  rw [h, sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hec : ((L + R - 1 : ℕ) : ℂ) = (((L : ℤ) + R - 1 : ℤ) : ℂ) := by
    exact_mod_cast (show ((L + R - 1 : ℕ) : ℤ) = (L : ℤ) + R - 1 by omega)
  rw [hec, show (((0 : ℤ) + 0 - 1 : ℤ) : ℂ) = -1 by norm_num, zero_sub,
    one_mul, mul_one, smul_mul_assoc]; congr 1
  rw [mul_assoc, mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2
  have h1 : (L + R - 1) * k + (L + R - 1) * (n - k) = (L + R - 1) * n := by
    rw [← mul_add, Nat.add_sub_of_le hkn]
  have h2 : (L + R) * k = k + (L + R - 1) * k := by
    calc (L + R) * k = (1 + (L + R - 1)) * k := by congr 1; omega
      _ = k + (L + R - 1) * k := by rw [add_mul, one_mul]
  omega

end WeylExpansions

/-! ### 4. Split cases, explicit coefficient sums, and sample closed-form boson expansions -/

section SplitCasesAndSampleExpansions

private lemma one_sub_natCast_add {L R : ℕ} (h : 1 ≤ L + R) :
    1 - (L : ℂ) - R = -((L + R - 1 : ℕ) : ℂ) := by
  have hc := congrArg (Nat.cast (R := ℂ)) (show (L + R - 1) + 1 = L + R by omega)
  push_cast at hc; linear_combination hc

/-- Excess-ordered Stirling expansion in $W_{\mathbb{C}}$ when $0 \le e' \le e$. -/
theorem stirlingExpansion_weyl_of_excess_ge {L R L' R' : ℕ} (hLR' : 1 ≤ L' + R')
    (hle : L' + R' ≤ L + R) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    (adag ^ L * a * adag ^ R) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-(e : ℂ)) (-(e' : ℂ)) ((R : ℂ) - R') n k •
        (adag ^ (e * n - e' * k) * (adag ^ L' * a * adag ^ R') ^ k) := by
  dsimp only
  have h := stirlingExpansion_weyl_of_le (L := L) (R := R) (L' := L') (R' := R')
    (E := L + R - 1) (by omega) (by omega) n
  rw [show L + R - 1 + 1 - L - R = 0 by omega, pow_zero, one_pow, one_mul] at h
  rw [h]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [one_sub_natCast_add (by omega), one_sub_natCast_add hLR']; congr 1
  rw [← pow_mul, ← pow_mul, ← pow_add]; congr 2
  rw [show L + R - 1 + 1 - L' - R' = (L + R - 1) - (L' + R' - 1) by omega]
  have hmul1 : (L' + R' - 1) * k ≤ (L + R - 1) * k := Nat.mul_le_mul_right k (by omega)
  have hmul2 : (L + R - 1) * k ≤ (L + R - 1) * n := Nat.mul_le_mul_left _ hkn
  have hd1 := Nat.sub_mul (L + R - 1) (L' + R' - 1) k
  have hd2 := Nat.mul_sub (L + R - 1) n k; omega

/-- Excess-ordered Stirling expansion in $W_{\mathbb{C}}$ when $0 \le e \le e'$. -/
theorem stirlingExpansion_weyl_of_excess_le {L R L' R' : ℕ} (hLR : 1 ≤ L + R)
    (hle : L + R ≤ L' + R') (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    adag ^ ((e' - e) * n) * (adag ^ L * a * adag ^ R) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-(e : ℂ)) (-(e' : ℂ)) ((R : ℂ) - R') n k •
        (adag ^ (e' * (n - k)) * (adag ^ L' * a * adag ^ R') ^ k) := by
  dsimp only
  have h := stirlingExpansion_weyl_of_le (L := L) (R := R) (L' := L') (R' := R')
    (E := L' + R' - 1) (by omega) (by omega) n
  rw [show L' + R' - 1 + 1 - L - R = (L' + R' - 1) - (L + R - 1) by omega,
    show L' + R' - 1 + 1 - L' - R' = 0 by omega, pow_zero, ← pow_mul] at h
  simp only [one_pow, mul_one] at h; rw [h]
  exact sum_congr rfl fun k _ ↦ by
    rw [one_sub_natCast_add hLR, one_sub_natCast_add (by omega), pow_mul]

/-- Unconditional finite-difference strided-factorial identity for
$(-e')^k S_{n,k}(-e, -e'; R - R')$ valid for all $e, e', R, R' \in \mathbb{C}$. -/
theorem neg_pow_mul_generalizedStirling_neg_neg_eq_sum (e e' R R' : ℂ) (n k : ℕ) :
    (-e') ^ k * generalizedStirling (-e) (-e') (R - R') n k = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ (k - j) * risingStridedFactorial e (R - R' - e' * (j : ℂ)) n /
        ((j.factorial : ℂ) * ((k - j).factorial : ℂ)) := by
  simpa [sub_eq_add_neg, neg_mul] using
    pow_mul_generalizedStirling_neg_eq_sum_strided e (-e') (R - R') n k

/-- Sharp finite-difference strided-factorial formula for $S_{n,k}(-e, -e'; R - R')$ when
$e' \neq 0$, restoring $(-e')^{-k}$ from $\hat S_{n,k} = (-e')^k k!\, S_{n,k}$. -/
theorem generalizedStirling_neg_neg_eq_sum {e e' : ℂ} (he' : e' ≠ 0) (R R' : ℂ) (n k : ℕ) :
    generalizedStirling (-e) (-e') (R - R') n k = (-e') ^ (-(k : ℤ)) *
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ (k - j) * risingStridedFactorial e (R - R' - e' * (j : ℂ)) n /
          ((j.factorial : ℂ) * ((k - j).factorial : ℂ)) := by
  rw [← neg_pow_mul_generalizedStirling_neg_neg_eq_sum, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero k (neg_ne_zero.mpr he'))]

/-- Concrete witness at $(L, R, L', R') = (3, 0, 2, 0)$ and $(n, k) = (1, 1)$ showing that
$S_{1,1}(-2, -1; 0) = 1$ whereas the unscaled finite-difference sum evaluates to $-1$. -/
theorem generalizedStirling_neg_neg_unscaled_sum_counterexample :
    1 ≤ 3 + 0 ∧ 1 ≤ 2 + 0 ∧ 2 + 0 ≤ 3 + 0 ∧ generalizedStirling (-2 : ℂ) (-1) 0 1 1 = 1 ∧
      (∑ j ∈ Finset.range (1 + 1),
        (-1 : ℂ) ^ (1 - j) * risingStridedFactorial (2 : ℂ) ((0 : ℂ) - 0 - 1 * (j : ℂ)) 1 /
          ((j.factorial : ℂ) * (((1 - j).factorial : ℂ)))) = -1 ∧
      generalizedStirling (-2 : ℂ) (-1) 0 1 1 ≠ ∑ j ∈ Finset.range (1 + 1),
        (-1 : ℂ) ^ (1 - j) * risingStridedFactorial (2 : ℂ) ((0 : ℂ) - 0 - 1 * (j : ℂ)) 1 /
          ((j.factorial : ℂ) * (((1 - j).factorial : ℂ))) := by
  refine ⟨by omega, by omega, by omega, generalizedStirling_self (-2 : ℂ) (-1) 0 1, ?_, ?_⟩
  · simp [Finset.sum_range_succ]
  · rw [generalizedStirling_self]; simp [Finset.sum_range_succ]; norm_num

/-- Equal-excess Stirling expansion in $W_{\mathbb{C}}$ ($L + R = L' + R' \ge 1$). -/
theorem stirlingExpansion_weyl_of_excess_eq {L R L' R' : ℕ} (hLR : 1 ≤ L + R)
    (heq : L + R = L' + R') (n : ℕ) :
    let e := L + R - 1
    (adag ^ L * a * adag ^ R) ^ n = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * risingStridedFactorial (e : ℂ) ((R : ℂ) - R') (n - k)) •
        (adag ^ (e * (n - k)) * (adag ^ L' * a * adag ^ R') ^ k) := by
  dsimp only
  have h := stirlingExpansion_weyl_of_excess_ge (L := L) (R := R) (L' := L') (R' := R')
    (heq ▸ hLR) (le_of_eq heq.symm) n
  dsimp only at h; rw [← heq] at h; rw [h]
  exact sum_congr rfl fun k _ ↦ by
    rw [generalizedStirling_same, ← risingStridedFactorial_eq_degenerateDescFactorial,
      ← Nat.mul_sub]

/-- Expansion of $({a^\dagger}^3 a)^n$ in powers of ${a^\dagger}^2 a$ via $S_{n,k}(-2, -1; 0)$. -/
theorem adag_cube_mul_a_pow_eq_sum_generalizedStirling (n : ℕ) :
    (adag ^ 3 * a) ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-2 : ℂ) (-1) 0 n k • (adag ^ (n - k) * (adag ^ 2 * a) ^ k) := by
  have h := stirlingExpansion_weyl_of_excess_ge (L := 3) (R := 0) (L' := 2) (R' := 0)
    (by omega) (by omega) n
  dsimp only at h
  simp only [pow_zero, mul_one, Nat.cast_zero, sub_self, show (3 + 0 - 1 : ℕ) = 2 by rfl,
    show (2 + 0 - 1 : ℕ) = 1 by rfl, Nat.cast_ofNat, Nat.cast_one, one_mul] at h
  rw [h, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_smul_comm, ← mul_assoc, ← pow_add, show n + (n - k) = 2 * n - k by omega]

/-- Closed-form factorial expansion of $({a^\dagger}^3 a)^n$ in powers of ${a^\dagger}^2 a$
($n \ge 1$). -/
theorem adag_cube_mul_a_pow_eq_sum_factorial {n : ℕ} (hn : 1 ≤ n) :
    (adag ^ 3 * a) ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      ((2 : ℂ) ^ (-((n - k : ℕ) : ℤ)) * (k : ℂ) * (n.choose k : ℂ) *
        ((2 * n - k - 1).factorial : ℂ) / (n.factorial : ℂ)) •
        (adag ^ (n - k) * (adag ^ 2 * a) ^ k) := by
  rw [adag_cube_mul_a_pow_eq_sum_generalizedStirling]; congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [generalizedStirling_neg_two_neg_one_zero_factorial hn hkn]

/-- Inverse expansion of ${a^\dagger}^n ({a^\dagger}^2 a)^n$ in powers of ${a^\dagger}^3 a$ via
$S_{n,k}(-1, -2; 0)$. -/
theorem adag_pow_mul_adag_sq_mul_a_pow_eq_sum_generalizedStirling (n : ℕ) :
    adag ^ n * (adag ^ 2 * a) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-1 : ℂ) (-2) 0 n k • (adag ^ (2 * (n - k)) * (adag ^ 3 * a) ^ k) := by
  have h := stirlingExpansion_weyl_of_excess_le (L := 2) (R := 0) (L' := 3) (R' := 0)
    (by omega) (by omega) n
  dsimp only at h; simpa using h

/-- Closed-form expansion of ${a^\dagger}^n ({a^\dagger}^2 a)^n$ in powers of ${a^\dagger}^3 a$.
-/
theorem adag_pow_mul_adag_sq_mul_a_pow_eq_sum_closedForm (n : ℕ) :
    adag ^ n * (adag ^ 2 * a) ^ n = ∑ k ∈ Finset.range (n + 1),
      ((-2 : ℂ) ^ (-((n - k : ℕ) : ℤ)) * ((n.factorial : ℂ) / (k.factorial : ℂ)) *
        (k.choose (n - k) : ℂ)) • (adag ^ (2 * (n - k)) * (adag ^ 3 * a) ^ k) := by
  rw [adag_pow_mul_adag_sq_mul_a_pow_eq_sum_generalizedStirling]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hhom := generalizedStirling_homogeneity (-1 : ℂ) 1 2 0 n k
  simp only [neg_one_mul, mul_zero] at hhom
  have hpow : (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ (-((n - k : ℕ) : ℤ)) =
      (-2 : ℂ) ^ (-((n - k : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, show (-2 : ℂ) = (-1 : ℂ) * 2 by ring,
      mul_pow, mul_inv,
      show ((-1 : ℂ) ^ (n - k))⁻¹ = (-1 : ℂ) ^ (n - k) by rw [← inv_pow, inv_neg, inv_one]]
  rw [hhom, generalizedStirling_one_two_zero hkn, ← mul_assoc, ← mul_assoc, hpow]

/-- Support characterization for $S_{n,k}(-1, -2; 0)$. -/
theorem generalizedStirling_neg_one_neg_two_zero_ne_zero_iff (n k : ℕ) :
    generalizedStirling (-1 : ℂ) (-2) 0 n k ≠ 0 ↔ k ≤ n ∧ n - k ≤ n / 2 := by
  have hhom := generalizedStirling_homogeneity (-1 : ℂ) 1 2 0 n k
  simp only [neg_one_mul, mul_zero] at hhom
  rw [hhom, mul_ne_zero_iff, and_iff_right (pow_ne_zero (n - k) (by norm_num : (-1 : ℂ) ≠ 0))]
  simpa using rBesselSecond_natCast_ne_zero_iff (R := ℂ) 0 n k

/-- Support-truncated closed-form expansion of ${a^\dagger}^n ({a^\dagger}^2 a)^n$ over
$\lceil n / 2 \rceil \le k \le n$. -/
theorem adag_pow_mul_adag_sq_mul_a_pow_eq_sum_Icc (n : ℕ) :
    adag ^ n * (adag ^ 2 * a) ^ n = ∑ k ∈ Finset.Icc (n - n / 2) n,
      ((-2 : ℂ) ^ (-((n - k : ℕ) : ℤ)) * ((n.factorial : ℂ) / (k.factorial : ℂ)) *
        (k.choose (n - k) : ℂ)) • (adag ^ (2 * (n - k)) * (adag ^ 3 * a) ^ k) := by
  rw [adag_pow_mul_adag_sq_mul_a_pow_eq_sum_closedForm]; symm
  refine sum_subset (fun k hk ↦ mem_range.mpr (by rw [mem_Icc] at hk; omega)) fun k hk hnot ↦ ?_
  rw [mem_range] at hk; rw [mem_Icc] at hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : k < n - k), Nat.cast_zero, mul_zero, zero_smul]

private lemma ascPochhammer_eval_neg_natCast_mul_factorial {R : Type*} [CommRing R] {M m : ℕ}
    (h : m ≤ M) :
    (ascPochhammer R m).eval (-(M : R)) * ((M - m).factorial : R) =
      (-1 : R) ^ m * (M.factorial : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : -(M : R) + (m : R) = -((M - m : ℕ) : R) := by
      have hc := congrArg (Nat.cast (R := R)) (show (M - m) + m = M by omega)
      push_cast at hc; linear_combination hc
    have hfac : ((M - m : ℕ) : R) * ((M - (m + 1)).factorial : R) = ((M - m).factorial : R) := by
      simpa using congrArg (Nat.cast (R := R)) (show (M - m) * (M - (m + 1)).factorial =
        (M - m).factorial by rw [show M - m = (M - (m + 1)) + 1 by omega, Nat.factorial_succ])
    calc (ascPochhammer R (m + 1)).eval (-(M : R)) * ((M - (m + 1)).factorial : R)
        = (ascPochhammer R m).eval (-(M : R)) * (-(M : R) + (m : R)) *
            ((M - (m + 1)).factorial : R) := by rw [ascPochhammer_succ_eval]
      _ = -((ascPochhammer R m).eval (-(M : R)) * ((M - m).factorial : R)) := by
            rw [hstep, ← hfac]; ring
      _ = (-1 : R) ^ (m + 1) * (M.factorial : R) := by rw [ih (le_of_lt h), pow_succ]; ring

/-- Closed-form factorial evaluation of $S_{n,k}(-2, -1; 1)$ for the unsigned $1$-Bessel numbers
of the first kind ($0 \le k \le n$). -/
theorem generalizedStirling_neg_two_neg_one_one_eq_factorial {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hk : k ≤ n) :
    generalizedStirling (-2 : K) (-1) 1 n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * ((2 * n - k).factorial : K) /
        ((k.factorial : K) * ((n - k).factorial : K)) := by
  rw [generalizedStirling_neg_two_neg_one_eq_desingularizedHypergeom (1 : K) n k, sub_self,
    desingularizedHypergeom_zero_upper]
  have harg : -2 * (n : K) + (k : K) = -((2 * n - k : ℕ) : K) := by
    have hc := congrArg (Nat.cast (R := K)) (show (2 * n - k) + k = 2 * n by omega)
    push_cast at hc; linear_combination hc
  have hpoch := ascPochhammer_eval_neg_natCast_mul_factorial (R := K)
    (show n - k ≤ 2 * n - k by omega)
  rw [show 2 * n - k - (n - k) = n by omega, ← harg] at hpoch
  have hpow : (-2 : K) ^ (-((n - k : ℕ) : ℤ)) * (-1 : K) ^ (n - k) =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, show (-2 : K) = 2 * (-1 : K) by ring,
      mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero (n - k) (by norm_num)), mul_one]
  have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
      (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk_ne : (k.factorial : K) * ((n - k).factorial : K) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
  apply mul_right_cancel₀ (mul_ne_zero hk_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  rw [← mul_assoc (_ / _), div_mul_cancel₀ _ hk_ne]
  linear_combination (-2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : K) *
    ((k.factorial : K) * ((n - k).factorial : K)) * hpoch +
    (-2 : K) ^ (-((n - k : ℕ) : ℤ)) * (-1 : K) ^ (n - k) * ((2 * n - k).factorial : K) * hchoose +
    (n.factorial : K) * ((2 * n - k).factorial : K) * hpow

/-- Companion expansion of $({a^\dagger}^2 a a^\dagger)^n$ in powers of ${a^\dagger}^2 a$ via
$S_{n,k}(-2, -1; 1)$. -/
theorem adag_sq_mul_a_mul_adag_pow_eq_sum_generalizedStirling (n : ℕ) :
    (adag ^ 2 * a * adag) ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-2 : ℂ) (-1) 1 n k • (adag ^ (n - k) * (adag ^ 2 * a) ^ k) := by
  have h := stirlingExpansion_weyl_of_excess_ge (L := 2) (R := 1) (L' := 2) (R' := 0)
    (by omega) (by omega) n
  dsimp only at h
  simp only [pow_one, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero, sub_zero,
    show (2 + 1 - 1 : ℕ) = 2 by rfl, show (2 + 0 - 1 : ℕ) = 1 by rfl, Nat.cast_ofNat,
    one_mul] at h
  rw [h, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_smul_comm, ← mul_assoc, ← pow_add, show n + (n - k) = 2 * n - k by omega]

/-- Companion closed-form factorial expansion of $({a^\dagger}^2 a a^\dagger)^n$ in powers of
${a^\dagger}^2 a$. -/
theorem adag_sq_mul_a_mul_adag_pow_eq_sum_factorial (n : ℕ) :
    (adag ^ 2 * a * adag) ^ n = adag ^ n * ∑ k ∈ Finset.range (n + 1),
      ((2 : ℂ) ^ (-((n - k : ℕ) : ℤ)) * ((2 * n - k).factorial : ℂ) /
        ((k.factorial : ℂ) * ((n - k).factorial : ℂ))) •
        (adag ^ (n - k) * (adag ^ 2 * a) ^ k) := by
  rw [adag_sq_mul_a_mul_adag_pow_eq_sum_generalizedStirling]; congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [generalizedStirling_neg_two_neg_one_one_eq_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))]

end SplitCasesAndSampleExpansions

/-! ### 5. Hypergeometric normal ordering of $({a^\dagger}^3 a)^n$ and Hermite triple -/

section HypergeometricNormalOrderingAndHermiteTriple

private lemma ascPochhammer_eval_mul_shift {R : Type*} [CommRing R] (x : R) (p q : ℕ) :
    (ascPochhammer R p).eval x * (ascPochhammer R q).eval (x + (p : R)) =
      (ascPochhammer R (p + q)).eval x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p + (q + 1) = (p + q) + 1 by omega, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ← mul_assoc, ih]
    push_cast; ring

/-- Normal ordering of $({a^\dagger}^3 a)^n$ in $W_{\mathbb{C}}$ with desingularized terminating
Gauss hypergeometric coefficients. -/
theorem adag_cube_mul_a_pow_normalOrdering_hypergeom (n : ℕ) :
    (adag ^ 3 * a) ^ n = adag ^ (2 * n) * ∑ k ∈ Finset.range (n + 1),
      ((2 : ℂ) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : ℂ) *
        desingularizedHypergeom (n - k) (-2 * (n : ℂ) + 1) (-2 * (n : ℂ) + (k : ℂ)) 2) •
        (adag ^ k * a ^ k) := by
  have h := normalOrdering_weyl (L := 3) (R := 0) (by omega) n; dsimp only at h
  simp only [pow_zero, mul_one, show 3 + 0 - 1 = 2 by rfl, ← pow_mul, Nat.cast_ofNat,
    Nat.cast_zero] at h
  rw [h]; congr 1; refine sum_congr rfl fun k _ ↦ ?_
  have hc := generalizedStirling_neg_two_one_eq_desingularizedHypergeom (0 : ℂ) n k
  rw [sub_zero] at hc; rw [hc]

/-- Alternating strided-factorial summation formula for $S_{n,k}(-2, 1; 0)$. -/
theorem generalizedStirling_neg_two_one_zero_eq_sum_strided {K : Type*} [Field K] [CharZero K]
    (n k : ℕ) :
    generalizedStirling (-2 : K) 1 0 n k = ∑ j ∈ Finset.range (k + 1),
      (-1 : K) ^ (k - j) * risingStridedFactorial (2 : K) (j : K) n /
        ((j.factorial : K) * ((k - j).factorial : K)) := by
  simpa using generalizedStirling_neg_one_strided_eq_sum (2 : K) 0 n k

/-- Matrix factorization $S_{n,k}(-2, 1; 0) = \sum_{j=k}^n \hat b_{n,j} \hat L_{j,k}$ in terms of
unsigned Bessel numbers of the first kind and unsigned Lah numbers. -/
theorem generalizedStirling_neg_two_one_zero_eq_sum_bessel_lah {R : Type*} [CommRing R]
    (n k : ℕ) :
    generalizedStirling (-2 : R) 1 0 n k =
      ∑ j ∈ Finset.Icc k n, unsignedBesselFirst n j * unsignedLah j k := by
  rcases lt_or_ge n k with hlt | _
  · rw [generalizedStirling_eq_zero_of_lt _ _ _ hlt, Icc_eq_empty (by omega), sum_empty]
  · have hmul := (generalizedStirling_mul_matrix (-2 : R) (-1) 1 0 0 n k).symm
    rw [add_zero] at hmul; rw [hmul]; symm
    simp only [unsignedBesselFirst_apply, unsignedLah_apply]
    refine sum_subset (fun j hj ↦ mem_range.mpr (by rw [mem_Icc] at hj; omega)) fun j hj hnot ↦ ?_
    rw [mem_range] at hj; rw [mem_Icc] at hnot
    rw [generalizedStirling_eq_zero_of_lt _ _ _ (by omega : j < k), mul_zero]

/-- Unfactored positive-term Pochhammer summation formula for $S_{n,k}(-2, 1; 0)$. -/
theorem generalizedStirling_neg_two_one_zero_eq_sum_pochhammer_unfactored {K : Type*} [Field K]
    [CharZero K] (n k : ℕ) :
    generalizedStirling (-2 : K) 1 0 n k = ∑ j ∈ Finset.Icc k n,
      ((2 : K) ^ (-((n - j : ℕ) : ℤ)) * (ascPochhammer K (n - j)).eval (n : K) *
        (ascPochhammer K (n - j)).eval (j : K) / ((n - j).factorial : K)) *
        ((j.choose k : K) * (ascPochhammer K (j - k)).eval (k : K)) := by
  rw [generalizedStirling_neg_two_one_zero_eq_sum_bessel_lah]; refine sum_congr rfl fun j hj ↦ ?_
  rcases mem_Icc.mp hj with ⟨_, hjn⟩
  rw [unsignedBesselFirst_apply, unsignedLah_apply, generalizedStirling_neg_two_neg_one_zero hjn,
    generalizedStirling_neg_one_one_zero]

/-- Factored positive-term summation formula for $S_{n,k}(-2, 1; 0)$. -/
theorem generalizedStirling_neg_two_one_zero_eq_pochhammer_mul_sum {K : Type*} [Field K]
    [CharZero K] (n k : ℕ) :
    generalizedStirling (-2 : K) 1 0 n k = (ascPochhammer K (n - k)).eval (k : K) *
      ∑ j ∈ Finset.Icc k n, (2 : K) ^ (-((n - j : ℕ) : ℤ)) *
        ((ascPochhammer K (n - j)).eval (n : K) / ((n - j).factorial : K)) *
        (j.choose k : K) := by
  rw [generalizedStirling_neg_two_one_zero_eq_sum_pochhammer_unfactored n k, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rcases mem_Icc.mp hj with ⟨hkj, _⟩
  have hpoch := ascPochhammer_eval_mul_shift (k : K) (j - k) (n - j)
  have hjc : (k : K) + ((j - k : ℕ) : K) = (j : K) := by exact_mod_cast Nat.add_sub_of_le hkj
  rw [hjc, show j - k + (n - j) = n - k by omega] at hpoch
  rw [← hpoch]; ring

/-- First $S_{n,k}(-2, 1; 1)$ expansion for $(a^\dagger a {a^\dagger}^2)^n {a^\dagger}^n$. -/
theorem adag_mul_a_mul_adag_sq_pow_mul_adag_pow (n : ℕ) :
    (adag * a * adag ^ 2) ^ n * adag ^ n = adag ^ (2 * n) * ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-2 : ℂ) 1 1 n k • ((a * adag ^ 2) ^ k * adag ^ (n - k)) := by
  have h := stirlingExpansion_weyl_left_right 1 2 0 2 n; dsimp only at h
  norm_num [← pow_mul, mul_sum, mul_smul_comm, mul_assoc] at h ⊢; exact h

/-- Second $S_{n,k}(-2, 1; 1)$ expansion for $({a^\dagger}^2 a a^\dagger)^n {a^\dagger}^n$. -/
theorem adag_sq_mul_a_mul_adag_pow_mul_adag_pow (n : ℕ) :
    (adag ^ 2 * a * adag) ^ n * adag ^ n = adag ^ (2 * n) * ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-2 : ℂ) 1 1 n k • ((adag * a * adag) ^ k * adag ^ (n - k)) := by
  have h := stirlingExpansion_weyl_left_right 2 1 1 1 n; dsimp only at h
  norm_num [← pow_mul, mul_sum, mul_smul_comm, mul_assoc] at h ⊢; exact h

/-- Tait–Toscano–Viskov form of the second $S_{n,k}(-2, 1; 1)$ boson expansion. -/
theorem adag_sq_mul_a_mul_adag_pow_mul_adag_pow_ttv (n : ℕ) :
    (adag ^ 2 * a * adag) ^ n * adag ^ n = adag ^ (2 * n) * ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-2 : ℂ) 1 1 n k • (adag ^ k * a ^ k * adag ^ n) := by
  rw [adag_sq_mul_a_mul_adag_pow_mul_adag_pow]; congr 1; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [taitToscanoViskov_weyl, mul_assoc (adag ^ k * a ^ k), ← pow_add, Nat.add_sub_of_le hkn]

/-- Third $S_{n,k}(-2, 1; 1)$ boson expansion for $({a^\dagger}^3 a)^n {a^\dagger}^n$. -/
theorem adag_cube_mul_a_pow_mul_adag_pow (n : ℕ) :
    (adag ^ 3 * a) ^ n * adag ^ n = adag ^ (2 * n) * ∑ k ∈ Finset.range (n + 1),
      generalizedStirling (-2 : ℂ) 1 1 n k • ((adag ^ 2 * a) ^ k * adag ^ (n - k)) := by
  have h := stirlingExpansion_weyl_left_right 3 0 2 0 n; dsimp only at h
  norm_num [← pow_mul, mul_sum, mul_smul_comm, mul_assoc] at h ⊢; exact h

/-- Non-vacuity witness confirming concrete non-commuting operator expansions on $W_{\mathbb{C}}$
and $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem exists_stirlingOrdering_witness :
    (adag ^ 3 * a) ^ 2 = adag ^ 6 * a ^ 2 + (3 : ℂ) • (adag ^ 5 * a) ∧
      (adag ^ 3 * a) ^ 2 ≠ adag ^ 6 * a ^ 2 ∧ generalizedStirling (-2 : ℂ) 1 0 2 1 = 3 ∧
      generalizedStirling (-2 : ℂ) 1 1 2 1 = 5 ∧
      xPow (-2) ^ 2 * (xPow 3 * Dx * xPow 0) ^ 2 ∈ balancedSubalgebraTilde := by
  have hexp := adag_cube_mul_a_pow_normalOrdering_hypergeom 2
  have hd0 : desingularizedHypergeom 2 (-2 * (2 : ℂ) + 1) (-2 * (2 : ℂ) + (0 : ℂ)) 2 = 0 := by
    rw [desingularizedHypergeom_def]
    simp [Finset.sum_range_succ, show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_eval]; ring
  have hd1 : desingularizedHypergeom 1 (-2 * (2 : ℂ) + 1) (-2 * (2 : ℂ) + (1 : ℂ)) 2 = 3 := by
    rw [desingularizedHypergeom_def]; simp [Finset.sum_range_succ]; ring
  have hc2 : (adag ^ 3 * a) ^ 2 = adag ^ 6 * a ^ 2 + (3 : ℂ) • (adag ^ 5 * a) := by
    rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, desingularizedHypergeom_zero,
      Nat.cast_zero, mul_one, Nat.cast_ofNat]
    rw [show 2 - 0 = 2 by rfl, show 2 - 1 = 1 by rfl, hd0, hd1]; norm_num
    rw [mul_add, mul_smul_comm, ← mul_assoc (adag ^ 4), ← pow_succ, ← mul_assoc, ← pow_add,
      add_comm]
  refine ⟨hc2, fun h ↦ ?_, ?_, ?_, ?_⟩
  · have h0 : (3 : ℂ) • (adag ^ 5 * a) = 0 :=
      add_left_cancel (hc2.symm.trans (by rw [h, add_zero]))
    have hpbw := congrArg (fun w ↦ WeylAlgebra.pbwCoeff w 5 1) h0
    have hX5 : adag ^ 5 * a = WeylAlgebra.X ℂ () ^ 5 * WeylAlgebra.D ℂ () ^ 1 := by
      simp [adag_def, a_def]
    rw [WeylAlgebra.pbwCoeff_smul, WeylAlgebra.pbwCoeff_zero, hX5,
      WeylAlgebra.pbwCoeff_X_pow_mul_D_pow] at hpbw; norm_num at hpbw
  · rw [generalizedStirling_neg_two_one_zero_eq_sum_strided]
    simp [Finset.sum_range_succ, risingStridedFactorial_succ]; norm_num
  · simp [generalizedStirling_succ_succ]; norm_num
  · have hbal := (normalOrdering_tilde_mem_balancedSubalgebraTilde 3 0 2).1
    rwa [show -(3 + (0 : ℂ) - 1) = -2 by norm_num] at hbal

end HypergeometricNormalOrderingAndHermiteTriple

end Papers.arxiv_2308_10332
