module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07071.Defs
public import PaperLib.Combinatorics.Enumerative.CongruenceWeakComposition
public import PaperLib.LinearAlgebra.Matrix.CirculantPrimeDivisibility
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Vandermonde, Circulant, Brualdi–Newman, and Sburlati Preliminaries

This module formalizes the linear-algebraic, spectral, combinatorial, and prime-divisibility
preliminaries on Vandermonde and row-circulant matrices for `arXiv:2310.07071v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_07071.det_vandermonde_complex`,
  `Papers.arxiv_2310_07071.rowCirculant_eq_sum_cyclicPermMatrix_pow`,
  `Papers.arxiv_2310_07071.det_rowCirculant_complex_exp`: Vandermonde determinant,
  $\mathcal{P}$-power expansion of `Matrix.rowCirculant`, and complex eigenvalue determinant.
- `Papers.arxiv_2310_07071.rank_rowCirculant_complex`,
  `Papers.arxiv_2310_07071.det_rowCirculant_complex_eq_zero_iff_common_root`,
  `Papers.arxiv_2310_07071.det_rowCirculant_dvd_prime_iff_not_isCoprime`,
  `Papers.arxiv_2310_07071.det_rowCirculant_dvd_prime_iff_common_root`: Ingleton's circulant
  rank formula over $\mathbb{C}$ and prime-divisibility criteria over $\mathbb{F}_p$ and
  $\overline{\mathbb{F}}_p$.
- `Papers.arxiv_2310_07071.congruenceTuples`, `Papers.arxiv_2310_07071.congruenceTupleCount`,
  `Papers.arxiv_2310_07071.mul_congruenceTupleCount_eq`,
  `Papers.arxiv_2310_07071.congruenceTupleCount_eq`: Brualdi–Newman enumeration of
  congruence-constrained weak compositions.
- `Papers.arxiv_2310_07071.GeneratesUnitsMod`,
  `Papers.arxiv_2310_07071.generatesUnitsMod_iff_orderOf_eq_totient`,
  `Papers.arxiv_2310_07071.prime_dvd_det_rowCirculant_iff`,
  `Papers.arxiv_2310_07071.prime_not_dvd_det_rowCirculant_iff`: Sburlati's prime-divisibility
  criterion for prime-order integer row-circulant determinants.

## Source correspondence

- `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
  - `\label{vander_det}`, `\label{vander}` (`L1898-2007`): `det_vandermonde_complex`.
  - `\label{circulant_general}` (`L2009-2037`): `rowCirculant_eq_sum_cyclicPermMatrix_pow`,
    `rowCirculant_fin4_example`.
  - `\label{circ_det_gen}` (`L2039-2102`): `det_rowCirculant_complex_exp`.
  - `\label{w_zero}` (`L2104-2119`): `rank_rowCirculant_complex`,
    `det_rowCirculant_complex_eq_zero_iff_common_root`.
  - `\label{w_zero_char_p}` (`L2121-2133`): `det_rowCirculant_dvd_prime_iff_not_isCoprime`,
    `det_rowCirculant_dvd_prime_iff_common_root`.
  - `\label{combo}` (`L2154-2232`): `congruenceTuples`, `congruenceTupleCount`,
    `mul_congruenceTupleCount_eq`, `congruenceTupleCount_eq`, `congruenceTupleCount_three`.
  - `\label{prime}` (`L2600-2608`): `GeneratesUnitsMod`,
    `generatesUnitsMod_iff_orderOf_eq_totient`, `prime_dvd_det_rowCirculant_iff`,
    `prime_not_dvd_det_rowCirculant_iff`, `sburlati_fin3_mod5_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2310_07071

/-! ### Vandermonde Determinant and Row-Circulant Spectral Formulas -/

/-- For any $x : \mathrm{Fin}\, n \to \mathbb{C}$, the determinant of `Matrix.vandermonde x`
equals $\prod_{i < j} (x_j - x_i)$. -/
theorem det_vandermonde_complex {n : ℕ} (x : Fin n → ℂ) :
    (Matrix.vandermonde x).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

private lemma cyclicPermMatrix_pow_apply_aux {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (r c : Fin n) :
    ((cyclicPermMatrix n R) ^ k) r c = if (r.val + k) % n = c.val then 1 else 0 := by
  induction k generalizing r c with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]; simp [Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    let m₀ : Fin n := ⟨(r.val + k) % n, Nat.mod_lt _ hn⟩
    rw [Finset.sum_eq_single m₀]
    · rw [ih r m₀, cyclicPermMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
        show (m₀.val + 1) % n = (r.val + (k + 1)) % n by
          dsimp only [m₀]; rw [Nat.mod_add_mod, Nat.add_assoc]]
    · intro m _ hm
      have hne : (r.val + k) % n ≠ m.val := fun heq ↦ hm (Fin.ext heq.symm)
      rw [ih r m, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ m₀) hmem

/-- Expansion $\mathcal{R}(x_0, \dots, x_{n-1}) = \sum_{i=0}^{n-1} x_i \mathcal{P}^i$ of a
row-circulant matrix in powers of `cyclicPermMatrix`. -/
theorem rowCirculant_eq_sum_cyclicPermMatrix_pow {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n)
    (x : Fin n → R) :
    Matrix.rowCirculant x = ∑ i : Fin n, x i • (cyclicPermMatrix n R) ^ (i : ℕ) := by
  have : NeZero n := ⟨hn.ne'⟩
  ext r c; rw [Matrix.rowCirculant_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, cyclicPermMatrix_pow_apply_aux hn]
  rw [Finset.sum_eq_single (c - r)]
  · have hrc : (r.val + (c - r).val) % n = c.val := by rw [← Fin.val_add, add_sub_cancel]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc h, mul_one]
  · intro i _ hi
    have hne : (r.val + i.val) % n ≠ c.val := by
      rw [← Fin.val_add]; exact fun heq ↦ hi (eq_sub_iff_add_eq'.mpr (Fin.ext heq))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ (c - r)) hmem

/-- Concrete $4 \times 4$ expansion $\mathcal{R}(0, 1, 2, 3) = \sum_{j=0}^3 j \, \mathcal{P}^j$
over $\mathbb{Z}$. -/
theorem rowCirculant_fin4_example :
    Matrix.rowCirculant (![0, 1, 2, 3] : Fin 4 → ℤ) =
      ∑ j : Fin 4, (![0, 1, 2, 3] j) • (cyclicPermMatrix 4 ℤ) ^ (j : ℕ) :=
  rowCirculant_eq_sum_cyclicPermMatrix_pow (by decide) ![0, 1, 2, 3]

/-- For $n > 0$ and $x : \mathrm{Fin}\, n \to \mathbb{C}$, with $\varepsilon = \exp(2 \pi i / n)$,
$\det(\mathrm{rowCirculant}\, x) = \prod_{k=0}^{n-1} \sum_{h=0}^{n-1} x_h \varepsilon^{k h}$. -/
theorem det_rowCirculant_complex_exp {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    (Matrix.rowCirculant x).det =
      ∏ k : Fin n, ∑ h : Fin n,
        x h * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) ^ (k.val * h.val) := by
  rw [Matrix.det_rowCirculant_eq_prod_eval (Complex.isPrimitiveRoot_exp n hn.ne') x]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.eval_circulantPoly]; exact Finset.sum_congr rfl fun h _ ↦ by rw [← pow_mul]

/-! ### Ingleton's Rank Formula and Characteristic-$p$ Singularity -/

/-- **Ingleton's rank theorem** over $\mathbb{C}$: for $n > 0$ and $x : \mathrm{Fin}\, n \to
\mathbb{C}$, the rank of `Matrix.rowCirculant x` equals $n - \deg(\gcd(f(X), X^n - 1))$. -/
theorem rank_rowCirculant_complex {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    (Matrix.rowCirculant x).rank =
      n - (EuclideanDomain.gcd (Matrix.circulantPoly x) (Polynomial.X ^ n - 1)).natDegree := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  exact Matrix.rank_rowCirculant_eq_sub_natDegree_gcd x

/-- Over $\mathbb{C}$ with $n > 0$, `Matrix.rowCirculant x` is singular if and only if
`Matrix.circulantPoly x` vanishes at a complex $n$-th root of unity. -/
theorem det_rowCirculant_complex_eq_zero_iff_common_root {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    (Matrix.rowCirculant x).det = 0 ↔
      ∃ ζ : ℂ, ζ ^ n = 1 ∧ (Matrix.circulantPoly x).eval ζ = 0 := by
  set ε : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
  have hε : IsPrimitiveRoot ε n := Complex.isPrimitiveRoot_exp n hn.ne'
  have : NeZero n := ⟨hn.ne'⟩
  rw [Matrix.det_rowCirculant_eq_zero_iff_exists_aeval_pow_eq_zero hε x]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨ε ^ (j : ℕ), by
      rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow], ?_⟩, ?_⟩
  · simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hj
  · rintro ⟨ζ, hζ_pow, hζ_eval⟩
    obtain ⟨k, hk_lt, rfl⟩ := hε.eq_pow_of_pow_eq_one hζ_pow
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hζ_eval

/-- For $n > 0$, a prime $p$, and $x : \mathrm{Fin}\, n \to \mathbb{Z}$, $p$ divides
$\det(\mathrm{rowCirculant}\, x)$ if and only if the reduced associated polynomial over
$\mathbb{Z}/p\mathbb{Z}$ is not coprime to $X^n - 1$. -/
theorem det_rowCirculant_dvd_prime_iff_not_isCoprime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (x : Fin n → ℤ) :
    (p : ℤ) ∣ (Matrix.rowCirculant x).det ↔
      ¬ IsCoprime (Matrix.circulantPoly (fun i ↦ (x i : ZMod p))) (Polynomial.X ^ n - 1) :=
  Matrix.det_rowCirculant_dvd_prime_iff_not_isCoprime hn hp x

/-- For $n > 0$ and a prime $p \nmid n$, $p$ divides $\det(\mathrm{rowCirculant}\, x)$ for
$x : \mathrm{Fin}\, n \to \mathbb{Z}$ if and only if the reduced associated polynomial and
$X^n - 1$ share a common root in $\overline{\mathbb{F}}_p$. -/
theorem det_rowCirculant_dvd_prime_iff_common_root {n p : ℕ} (hn : 0 < n) [Fact p.Prime]
    (hpn : ¬ p ∣ n) (x : Fin n → ℤ) :
    (p : ℤ) ∣ (Matrix.rowCirculant x).det ↔
      ∃ ζ : AlgebraicClosure (ZMod p),
        ζ ^ n = 1 ∧
          Polynomial.aeval ζ (Matrix.circulantPoly (fun i ↦ (x i : ZMod p))) = 0 :=
  Matrix.det_rowCirculant_dvd_prime_iff_common_root hn hpn x

/-! ### Brualdi–Newman Enumeration of Congruence-Constrained Weak Compositions -/

/-- The finite set of nonnegative integer $n$-tuples $(x_0, \dots, x_{n-1})$ satisfying
$\sum_{i=0}^{n-1} x_i = n$ and $\sum_{i=0}^{n-1} i \, x_i \equiv 0 \pmod n$. -/
def congruenceTuples (n : ℕ) : Finset (Fin n → ℕ) :=
  Combinatorics.congruenceWeakCompositions n

theorem congruenceTuples_def (n : ℕ) :
    congruenceTuples n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
        (fun x ↦ (∑ i : Fin n, x i = n) ∧ (∑ i : Fin n, i.val * x i) % n = 0) := by
  rw [congruenceTuples, Combinatorics.congruenceWeakCompositions_def,
    Finset.CountingToolbox.weakCompositions_def, Finset.filter_filter]

@[simp, grind =]
theorem mem_congruenceTuples {n : ℕ} {x : Fin n → ℕ} :
    x ∈ congruenceTuples n ↔
      (∑ i : Fin n, x i = n) ∧ (∑ i : Fin n, i.val * x i) % n = 0 :=
  Combinatorics.mem_congruenceWeakCompositions

/-- The Brualdi–Newman count $F(n) = |\mathrm{congruenceTuples}(n)|$. -/
def congruenceTupleCount (n : ℕ) : ℕ :=
  Combinatorics.congruenceWeakCompositionCount n

theorem congruenceTupleCount_def (n : ℕ) :
    congruenceTupleCount n = (congruenceTuples n).card :=
  Combinatorics.congruenceWeakCompositionCount_def n

/-- **Brualdi–Newman theorem** (natural-number form): for $n > 0$,
$n \, F(n) = \sum_{d \mid n} \binom{2d - 1}{d} \varphi(n / d)$. -/
theorem mul_congruenceTupleCount_eq {n : ℕ} (hn : 0 < n) :
    n * congruenceTupleCount n =
      ∑ d ∈ n.divisors, Nat.choose (2 * d - 1) d * Nat.totient (n / d) :=
  Combinatorics.mul_congruenceWeakCompositionCount_eq hn

/-- **Brualdi–Newman theorem** over $\mathbb{R}$: for $n > 0$,
$F(n) = \frac{1}{n} \sum_{d \mid n} \binom{2d - 1}{d} \varphi(n / d)$. -/
theorem congruenceTupleCount_eq {n : ℕ} (hn : 0 < n) :
    (congruenceTupleCount n : ℝ) =
      (1 / (n : ℝ)) *
        ∑ d ∈ n.divisors, (Nat.choose (2 * d - 1) d : ℝ) * (Nat.totient (n / d) : ℝ) :=
  Combinatorics.congruenceWeakCompositionCount_eq hn

/-- Concrete verification $F(3) = 4$, witnessing $(3, 0, 0)$, $(0, 3, 0)$, $(0, 0, 3)$,
and $(1, 1, 1)$. -/
theorem congruenceTupleCount_three : congruenceTupleCount 3 = 4 :=
  Combinatorics.congruenceWeakCompositionCount_three

/-! ### Sburlati's Prime-Divisibility Criterion for Prime-Order Circulant Determinants -/

/-- Predicate asserting that the residue class $p \bmod n$ lifts to a unit in
$(\mathbb{Z}/n\mathbb{Z})^\times$ generating the entire multiplicative group. -/
def GeneratesUnitsMod (p n : ℕ) : Prop :=
  Nat.GeneratesUnitsMod p n

@[simp, grind =]
theorem generatesUnitsMod_iff (p n : ℕ) :
    GeneratesUnitsMod p n ↔
      ∃ u : (ZMod n)ˣ, (u : ZMod n) = (p : ZMod n) ∧ Subgroup.zpowers u = ⊤ :=
  Nat.generatesUnitsMod_iff p n

/-- When $\gcd(p, n) = 1$ and $n > 0$, `GeneratesUnitsMod p n` holds if and only if the
multiplicative order of `ZMod.unitOfCoprime p hcop` in $(\mathbb{Z}/n\mathbb{Z})^\times$ equals
$\varphi(n)$. -/
theorem generatesUnitsMod_iff_orderOf_eq_totient {p n : ℕ} [NeZero n] (hcop : Nat.Coprime p n) :
    GeneratesUnitsMod p n ↔ orderOf (ZMod.unitOfCoprime p hcop) = Nat.totient n :=
  Nat.generatesUnitsMod_iff_orderOf_eq_totient hcop

/-- **Sburlati's prime-divisibility lemma**: if $n$ and $p$ are distinct primes such that
$p \bmod n$ generates $(\mathbb{Z}/n\mathbb{Z})^\times$, then for any integer vector
$z : \mathrm{Fin}\, n \to \mathbb{Z}$, $p \mid \det(\mathrm{rowCirculant}\, z)$ if and only if
either $p \mid \sum_{i=0}^{n-1} z_i$ or $z_i \equiv z_j \pmod p$ for all $i, j$. -/
theorem prime_dvd_det_rowCirculant_iff {n p : ℕ} (hn : n.Prime) (hp : p.Prime) (hnp : n ≠ p)
    (hgen : GeneratesUnitsMod p n) (z : Fin n → ℤ) :
    (p : ℤ) ∣ (Matrix.rowCirculant z).det ↔
      ((p : ℤ) ∣ ∑ i : Fin n, z i) ∨ (∀ i j : Fin n, z i ≡ z j [ZMOD p]) :=
  Matrix.prime_dvd_det_rowCirculant_iff hn hp hnp hgen z

/-- Contrapositive form of Sburlati's lemma: under the same hypotheses, $p \nmid
\det(\mathrm{rowCirculant}\, z)$ if and only if $p \nmid \sum_{i=0}^{n-1} z_i$ and there exist
$i, j$ with $z_i \not\equiv z_j \pmod p$. -/
theorem prime_not_dvd_det_rowCirculant_iff {n p : ℕ} (hn : n.Prime) (hp : p.Prime) (hnp : n ≠ p)
    (hgen : GeneratesUnitsMod p n) (z : Fin n → ℤ) :
    ¬ (p : ℤ) ∣ (Matrix.rowCirculant z).det ↔
      ¬ ((p : ℤ) ∣ ∑ i : Fin n, z i) ∧ ∃ i j : Fin n, ¬ z i ≡ z j [ZMOD p] :=
  Matrix.prime_not_dvd_det_rowCirculant_iff hn hp hnp hgen z

/-- Non-vacuity witness for Sburlati's criterion (`n = 3`, `p = 5`, `z = (2, 32, 8)`):
$5 \bmod 3 = 2$ generates $(\mathbb{Z}/3\mathbb{Z})^\times$, $5 \nmid (2 + 32 + 8)$, and
$2 \not\equiv 8 \pmod 5$, so $5 \nmid \det(\mathrm{rowCirculant}\, (2, 32, 8))$. -/
theorem sburlati_fin3_mod5_witness :
    GeneratesUnitsMod 5 3 ∧
      ¬ (5 : ℤ) ∣ (Matrix.rowCirculant (![2, 32, 8] : Fin 3 → ℤ)).det :=
  Matrix.sburlati_rowCirculant_fin3_mod5_witness

end Papers.arxiv_2310_07071
