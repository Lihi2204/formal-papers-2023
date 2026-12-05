module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_08493.ArithmeticBounds

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Coprime Monic Harmonic Sums and Möbius Asymptotics over $\mathbb{F}_q[T]$

Exact Möbius divisor expansions, sharp repaired asymptotic estimates, and finite-field
counterexamples under standard Lean axioms for the coprime monic harmonic sum
$$\sum_{\substack{A \in \mathbb{A}^+_{\le x} \\ (A H, R) = 1}} \frac{1}{|A|}$$
over a finite field $\mathbb{F}_q$.

## Main declarations

* `Papers.arxiv_2306_08493.coprimeHarmonicSum`,
  `Papers.arxiv_2306_08493.coprimeHarmonicSum_def`,
  `Papers.arxiv_2306_08493.coprimeHarmonicSum_le_add_one`,
  `Papers.arxiv_2306_08493.coprimeHarmonicSum_eq_zero_of_not_isCoprime`,
  `Papers.arxiv_2306_08493.coprimeHarmonicSum_eq_of_isCoprime`: coprime monic harmonic sum,
  trivial upper bound $x + 1$, vanishing when $\neg \mathrm{IsCoprime}\ R\ H$, and independence of
  $H$ when $\mathrm{IsCoprime}\ R\ H$.
* `Papers.arxiv_2306_08493.coprimeHarmonicSum_eq_sum_filter_monicDivisors`,
  `Papers.arxiv_2306_08493.sum_monicDivisors_polyMoebius_div_polyNorm_mul_sub_add_one`,
  `Papers.arxiv_2306_08493.sum_filter_gt_monicDivisors_eq_zero_of_le_succ`,
  `Papers.arxiv_2306_08493.abs_sum_filter_gt_monicDivisors_le`: exact degree-truncated Möbius
  divisor expansion, full Möbius sum evaluation, vanishing of the divisor tail for
  $\deg(R) \le x + 1$, and sharp tail bound $2^{\omega(R)} q^{-x - 1}$ for all $x \in \mathbb{N}$.
* `Papers.arxiv_2306_08493.abs_coprimeHarmonicSum_sub_le_of_le`,
  `Papers.arxiv_2306_08493.abs_coprimeHarmonicSum_sub_le_log_of_two_le`,
  `Papers.arxiv_2306_08493.abs_coprimeHarmonicSum_sub_le`,
  `Papers.arxiv_2306_08493.abs_coprimeHarmonicSum_sub_le_of_two_le`,
  `Papers.arxiv_2306_08493.abs_sum_monicPolysLt_filter_inv_polyNorm_sub_le`: sharp repaired
  high-cutoff and general asymptotic bounds for the coprime monic harmonic sum.
* `Papers.arxiv_2306_08493.odd_card_zmod_three`,
  `Papers.arxiv_2306_08493.counterexampleH`, `Papers.arxiv_2306_08493.counterexampleR`,
  `Papers.arxiv_2306_08493.not_exists_maintermlemma_unrepaired`,
  `Papers.arxiv_2306_08493.exists_counterexample_maintermlemma_unrepaired`,
  `Papers.arxiv_2306_08493.not_exists_const_coprimeHarmonicSum_without_isCoprime`,
  `Papers.arxiv_2306_08493.not_exists_const_coprimeHarmonicSum_log_polyOmega_one`: concrete
  $\mathbb{F}_3[T]$ counterexamples refuting the unrepaired main-term factor $|H|$ and the
  omission of coprimality and shifted-logarithm hypotheses.

## Source correspondence

* `main.tex`, Section 3:
  * Lemma 3.2 `\thlabel{maintermlemma}` (lines 313–363), including `\label{Lemma3.2sum1}`
    (line 327) and `\label{Ch9maintermsumexpand}` (lines 340–344):
    `coprimeHarmonicSum`, `coprimeHarmonicSum_eq_sum_filter_monicDivisors`,
    `sum_monicDivisors_polyMoebius_div_polyNorm_mul_sub_add_one`,
    `abs_sum_filter_gt_monicDivisors_le`, `abs_coprimeHarmonicSum_sub_le_of_le`,
    `abs_coprimeHarmonicSum_sub_le_log_of_two_le`, `abs_coprimeHarmonicSum_sub_le`,
    `abs_coprimeHarmonicSum_sub_le_neg_rpow`, `abs_coprimeHarmonicSum_sub_le_of_two_le`,
    `not_exists_maintermlemma_unrepaired`.

## Formalization Notes

* In `arXiv:2306.08493v1`, Lemma 3.2 (`\thlabel{maintermlemma}`, lines 313–363) states that for
  monic $H, R \in \mathbb{F}_q[T]$ with $\deg(H) < \deg(R)$ and integer $x \ge 1$,
  $\sum_{A \in \mathbb{A}^+_{\le x},\, (A H, R) = 1} |A|^{-1}$ equals
  $|H| \frac{\phi(R)}{|R|} (x + \deg(H)) + O(|H| \log \omega(R))$ when $x \ge \deg(R) - \deg(H)$
  (eq. (3.2), line 316), plus $O(2^{\omega(R)} q^{-x} (x + \deg(H)))$ when
  $x < \deg(R) - \deg(H)$ (eq. (3.3), line 320). In the proof (line 330), the substitution
  $E L = A H$ sums over all monic $L$ of degree at most $x + \deg(H) - \deg(E)$ without imposing
  the divisibility condition $H \mid E L$. This introduces three discrepancies:
  1. When $(H, R) \neq 1$, no $A$ satisfies $(A H, R) = 1$, so the sum vanishes identically
     (`coprimeHarmonicSum_eq_zero_of_not_isCoprime`,
     `not_exists_const_coprimeHarmonicSum_without_isCoprime`).
  2. When $(H, R) = 1$, $(A H, R) = 1 \iff (A, R) = 1$ (`coprimeHarmonicSum_eq_of_isCoprime`), so
     the sum is independent of $H$: the factor $|H|$ and degree shift $+\deg(H)$ in the main term
     are absent, and the high-degree divisor tail vanishes for $\deg(R) \le x + 1$ (in particular
     for $\deg(R) \le x$). Over $\mathbb{F}_3[T]$ ($q = 3$ odd), $H = T - 1$ and $R = T(T + 1)$
     satisfy $\deg(H) = 1 < 2 = \deg(R)$, $(H, R) = 1$, and $\omega(R) = 2$, yet the unrepaired
     main term $\frac{4}{3}(x + 1)$ diverges linearly from the sum ($\le x + 1$) as $x \to \infty$
     (`not_exists_maintermlemma_unrepaired`).
  3. As in Lemma 2.4 (`ArithmeticBounds`), $\log \omega(R) = 0$ when $\omega(R) = 1$, whereas for
     $H = T - 1$ and $R = T^2$ over $\mathbb{F}_3[T]$ the remainder equals $1 / 3 > 0$ for all
     $x \ge 1$ (`not_exists_const_coprimeHarmonicSum_log_polyOmega_one`). The repaired bounds use
     $\log(\omega(R) + 2)$ unconditionally (`abs_coprimeHarmonicSum_sub_le_of_le`,
     `abs_coprimeHarmonicSum_sub_le`) and $\log \omega(R)$ when $\omega(R) \ge 2$
     (`abs_coprimeHarmonicSum_sub_le_log_of_two_le`, `abs_coprimeHarmonicSum_sub_le_of_two_le`).
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Coprime Monic Harmonic Sum and Basic Reductions -/

section BasicAPI

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Sum $\sum_{A \in \mathbb{A}^+_{\le x},\, (A H, R) = 1} |A|^{-1}$ of inverse polynomial norms
over monic polynomials `A : Fq[X]` of degree at most `x` such that `IsCoprime R (A * H)`. -/
noncomputable def coprimeHarmonicSum (H R : Fq[X]) (x : ℕ) : ℝ := by
  classical
  exact ∑ A ∈ (monicPolysLe Fq x).filter (fun A ↦ IsCoprime R (A * H)),
    (Polynomial.polyNorm A : ℝ)⁻¹

/-- Definitional unfolding of `coprimeHarmonicSum`. -/
theorem coprimeHarmonicSum_def (H R : Fq[X]) (x : ℕ)
    [DecidablePred (fun A : Fq[X] ↦ IsCoprime R (A * H))] :
    coprimeHarmonicSum H R x =
      ∑ A ∈ (monicPolysLe Fq x).filter (fun A ↦ IsCoprime R (A * H)),
        (Polynomial.polyNorm A : ℝ)⁻¹ := by
  unfold coprimeHarmonicSum
  congr 1; ext A; simp

/-- Nonnegativity of `coprimeHarmonicSum H R x`. -/
theorem coprimeHarmonicSum_nonneg (H R : Fq[X]) (x : ℕ) : 0 ≤ coprimeHarmonicSum H R x := by
  classical
  rw [coprimeHarmonicSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Monotonicity of `coprimeHarmonicSum H R x` in the degree cutoff `x`. -/
theorem coprimeHarmonicSum_mono (H R : Fq[X]) {x y : ℕ} (hxy : x ≤ y) :
    coprimeHarmonicSum H R x ≤ coprimeHarmonicSum H R y := by
  classical
  rw [coprimeHarmonicSum_def, coprimeHarmonicSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_)
    (fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
  obtain ⟨hAmem, hcop⟩ := Finset.mem_filter.mp hA
  obtain ⟨hAm, hAx⟩ := mem_monicPolysLe.mp hAmem
  exact Finset.mem_filter.mpr ⟨mem_monicPolysLe.mpr ⟨hAm, hAx.trans hxy⟩, hcop⟩

/-- Trivial upper bound `coprimeHarmonicSum H R x ≤ x + 1` obtained by dropping the coprimality
filter. -/
theorem coprimeHarmonicSum_le_add_one (H R : Fq[X]) (x : ℕ) :
    coprimeHarmonicSum H R x ≤ (x : ℝ) + 1 := by
  classical
  rw [coprimeHarmonicSum_def]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)).trans (sum_monicPolysLe_inv_polyNorm x).le

/-- When `R` and `H` are not coprime, no polynomial `A` satisfies `IsCoprime R (A * H)`, so
`coprimeHarmonicSum H R x = 0`. -/
theorem coprimeHarmonicSum_eq_zero_of_not_isCoprime {H R : Fq[X]} (hncop : ¬ IsCoprime R H)
    (x : ℕ) : coprimeHarmonicSum H R x = 0 := by
  classical
  rw [coprimeHarmonicSum_def, Finset.sum_eq_zero]
  intro A hA
  exact (hncop ((Finset.mem_filter.mp hA).2.of_mul_right_right)).elim

/-- When `IsCoprime R H`, the condition `IsCoprime R (A * H)` is equivalent to `IsCoprime R A`, so
`coprimeHarmonicSum H R x = coprimeHarmonicSum 1 R x`. -/
theorem coprimeHarmonicSum_eq_of_isCoprime {H R : Fq[X]} (hcop : IsCoprime R H) (x : ℕ) :
    coprimeHarmonicSum H R x = coprimeHarmonicSum 1 R x := by
  classical
  rw [coprimeHarmonicSum_def, coprimeHarmonicSum_def]
  congr 1; ext A
  simp only [Finset.mem_filter, mul_one, IsCoprime.mul_right_iff, and_iff_left hcop]

/-- Unfolding `coprimeHarmonicSum 1 R x` directly as a filter by `IsCoprime R A`. -/
theorem coprimeHarmonicSum_one_left (R : Fq[X]) (x : ℕ)
    [DecidablePred (fun A : Fq[X] ↦ IsCoprime R A)] :
    coprimeHarmonicSum 1 R x =
      ∑ A ∈ (monicPolysLe Fq x).filter (fun A ↦ IsCoprime R A),
        (Polynomial.polyNorm A : ℝ)⁻¹ := by
  classical
  rw [coprimeHarmonicSum_def]
  congr 1; ext A; simp

/-- At modulus `R = 1`, every polynomial is coprime to `1`, so
`coprimeHarmonicSum H 1 x = x + 1`. -/
@[simp, grind =]
theorem coprimeHarmonicSum_one_right (H : Fq[X]) (x : ℕ) :
    coprimeHarmonicSum H 1 x = (x : ℝ) + 1 := by
  classical
  rw [coprimeHarmonicSum_def, Finset.filter_true_of_mem (fun _ _ ↦ isCoprime_one_left),
    sum_monicPolysLe_inv_polyNorm]

/-- At cutoff `x = 0`, `coprimeHarmonicSum H R 0` is `1` if `IsCoprime R H` and `0` otherwise. -/
theorem coprimeHarmonicSum_zero (H R : Fq[X]) [Decidable (IsCoprime R H)] :
    coprimeHarmonicSum H R 0 = if IsCoprime R H then 1 else 0 := by
  by_cases hcop : IsCoprime R H
  · classical
    rw [ite_eq_left hcop, coprimeHarmonicSum_eq_of_isCoprime hcop, coprimeHarmonicSum_one_left,
      monicPolysLe_zero, Finset.filter_singleton, ite_eq_left isCoprime_one_right,
      Finset.sum_singleton, Polynomial.polyNorm_one, Nat.cast_one, inv_one]
  · rw [ite_eq_right hcop, coprimeHarmonicSum_eq_zero_of_not_isCoprime hcop]

/-- Rewriting the coprime harmonic sum over `monicPolysLt Fq (x + 1)` as
`coprimeHarmonicSum H R x`. -/
theorem sum_monicPolysLt_succ_filter_inv_polyNorm (H R : Fq[X]) (x : ℕ)
    [DecidablePred (fun A : Fq[X] ↦ IsCoprime R (A * H))] :
    ∑ A ∈ (monicPolysLt Fq (x + 1)).filter (fun A ↦ IsCoprime R (A * H)),
        (Polynomial.polyNorm A : ℝ)⁻¹ =
      coprimeHarmonicSum H R x := by
  rw [monicPolysLt_succ, coprimeHarmonicSum_def]

end BasicAPI

/-! ### 2. Exact Möbius Divisor Expansion and High-Degree Tail Estimates -/

section MoebiusExpansion

variable {Fq : Type*} [Field Fq] [Finite Fq]

omit [Finite Fq] in
/-- Möbius indicator identity over monic common divisors of monic `R` and arbitrary `A`. -/
private theorem sum_filter_monicDivisors_dvd_polyMoebius {R : Fq[X]} (hR : R.Monic) (A : Fq[X])
    [DecidablePred (fun E : Fq[X] ↦ E ∣ A)] [Decidable (IsCoprime R A)] :
    ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ E ∣ A), polyMoebius E =
      if IsCoprime R A then 1 else 0 := by
  classical
  let g₀ := EuclideanDomain.gcd R A
  have hg₀ : g₀ ≠ 0 := fun h0 ↦ hR.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨hGm, hassoc⟩ := monicAssociate_spec hg₀
  let G := C g₀.leadingCoeff⁻¹ * g₀
  have hdvd_g₀ : ∀ E : Fq[X], E ∣ g₀ ↔ E ∣ R ∧ E ∣ A := fun E ↦
    ⟨fun h ↦ ⟨h.trans (EuclideanDomain.gcd_dvd_left R A),
      h.trans (EuclideanDomain.gcd_dvd_right R A)⟩,
      fun ⟨⟨qR, hER⟩, ⟨qA, hEA⟩⟩ ↦
        ⟨qR * EuclideanDomain.gcdA R A + qA * EuclideanDomain.gcdB R A, by
          change g₀ = E * _
          rw [show g₀ = R * EuclideanDomain.gcdA R A + A * EuclideanDomain.gcdB R A from
            EuclideanDomain.gcd_eq_gcd_ab R A, hER, hEA]
          ring⟩⟩
  have hfilter : (Polynomial.monicDivisors R).filter (fun E ↦ E ∣ A) =
      Polynomial.monicDivisors G := by
    ext E
    rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hR.ne_zero,
      mem_monicDivisors_of_ne_zero hGm.ne_zero, ← hassoc.dvd_iff_dvd_right,
      hdvd_g₀, and_assoc]
  have hG1_iff : G = 1 ↔ IsCoprime R A := by
    refine ⟨fun hG1 ↦ ?_, fun hcop ↦ ?_⟩
    · have hu : IsUnit g₀ := associated_one_iff_isUnit.mp (hG1 ▸ hassoc)
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hab : g₀ = R * EuclideanDomain.gcdA R A + A * EuclideanDomain.gcdB R A :=
        EuclideanDomain.gcd_eq_gcd_ab R A
      exact ⟨v * EuclideanDomain.gcdA R A, v * EuclideanDomain.gcdB R A, by
        calc v * EuclideanDomain.gcdA R A * R + v * EuclideanDomain.gcdB R A * A
          _ = (R * EuclideanDomain.gcdA R A + A * EuclideanDomain.gcdB R A) * v := by ring
          _ = 1 := by rw [← hab, hv]⟩
    · have hdvdG_R : G ∣ R := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left R A)
      have hdvdG_A : G ∣ A := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right R A)
      exact monic_eq_one_of_isUnit hGm
        (isCoprime_self.mp (isCoprime_of_dvd_of_dvd hcop hdvdG_R hdvdG_A))
  rw [hfilter, sum_monicDivisors_polyMoebius hGm]
  by_cases hcop : IsCoprime R A
  · rw [ite_eq_left (hG1_iff.mpr hcop), ite_eq_left hcop]
  · rw [ite_eq_right (mt hG1_iff.mp hcop), ite_eq_right hcop]

/-- Harmonic norm sum over monic multiples of a monic polynomial `E` up to degree `x`. -/
private theorem sum_monicPolysLe_filter_dvd_inv_polyNorm {E : Fq[X]} (hEm : E.Monic) (x : ℕ)
    [DecidablePred (fun A : Fq[X] ↦ E ∣ A)] :
    ∑ A ∈ (monicPolysLe Fq x).filter (fun A ↦ E ∣ A), (Polynomial.polyNorm A : ℝ)⁻¹ =
      if E.natDegree ≤ x then
        ((Polynomial.polyNorm E : ℝ)⁻¹) * ((x : ℝ) - (E.natDegree : ℝ) + 1)
      else 0 := by
  by_cases hEx : E.natDegree ≤ x
  · rw [ite_eq_left hEx]
    have hbij :
        ∑ A ∈ (monicPolysLe Fq x).filter (fun A ↦ E ∣ A), (Polynomial.polyNorm A : ℝ)⁻¹ =
        ∑ L ∈ monicPolysLe Fq (x - E.natDegree),
          ((Polynomial.polyNorm E : ℝ)⁻¹ * (Polynomial.polyNorm L : ℝ)⁻¹) := by
      symm
      refine Finset.sum_bij (fun L _ ↦ E * L) ?_ ?_ ?_ ?_
      · intro L hL
        obtain ⟨hLm, hLdeg⟩ := mem_monicPolysLe.mp hL
        refine Finset.mem_filter.mpr ⟨mem_monicPolysLe.mpr ⟨hEm.mul hLm, ?_⟩, dvd_mul_right E L⟩
        rw [hEm.natDegree_mul hLm]; omega
      · exact fun _ _ _ _ h ↦ mul_right_injective₀ hEm.ne_zero h
      · intro A hA
        obtain ⟨hAmem, ⟨L, rfl⟩⟩ := Finset.mem_filter.mp hA
        obtain ⟨hELm, hELdeg⟩ := mem_monicPolysLe.mp hAmem
        have hLm : L.Monic := monic_of_mul_monic_left hEm hELm
        rw [hEm.natDegree_mul hLm] at hELdeg
        exact ⟨L, mem_monicPolysLe.mpr ⟨hLm, by omega⟩, rfl⟩
      · intro L _
        rw [Polynomial.polyNorm_mul, Nat.cast_mul, mul_inv]
    rw [hbij, ← Finset.mul_sum, sum_monicPolysLe_inv_polyNorm, Nat.cast_sub hEx]
  · rw [ite_eq_right hEx]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    obtain ⟨hAmem, hdvd⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAm, hAdeg⟩ := mem_monicPolysLe.mp hAmem
    exact (hEx ((Polynomial.natDegree_le_of_dvd hdvd hAm.ne_zero).trans hAdeg)).elim

/-- **Exact Möbius divisor expansion** at `H = 1`: for monic `R : Fq[X]` and `x : ℕ`,
`coprimeHarmonicSum 1 R x` equals
`∑ E ∈ (monicDivisors R).filter (fun E ↦ E.natDegree ≤ x), (μ(E) / |E|) * (x - deg(E) + 1)`. -/
theorem coprimeHarmonicSum_one_left_eq_sum_filter_monicDivisors {R : Fq[X]} (hR : R.Monic)
    (x : ℕ) :
    coprimeHarmonicSum 1 R x =
      ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ E.natDegree ≤ x),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1) := by
  classical
  rw [coprimeHarmonicSum_one_left, Finset.sum_filter]
  have hrewrite : ∀ A ∈ monicPolysLe Fq x,
      (if IsCoprime R A then (Polynomial.polyNorm A : ℝ)⁻¹ else 0) =
        ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ E ∣ A),
          (polyMoebius E : ℝ) * (Polynomial.polyNorm A : ℝ)⁻¹ := fun A _ ↦ by
    have hmob := congrArg (Int.cast : ℤ → ℝ) (sum_filter_monicDivisors_dvd_polyMoebius hR A)
    push_cast at hmob
    rw [← Finset.sum_mul, hmob]
    by_cases hcop : IsCoprime R A
    · rw [ite_eq_left hcop, ite_eq_left hcop, one_mul]
    · rw [ite_eq_right hcop, ite_eq_right hcop, zero_mul]
  rw [Finset.sum_congr rfl hrewrite]
  have hswap :
      (∑ A ∈ monicPolysLe Fq x,
        ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ E ∣ A),
          (polyMoebius E : ℝ) * (Polynomial.polyNorm A : ℝ)⁻¹) =
      ∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℝ) *
          ∑ A ∈ (monicPolysLe Fq x).filter (fun A ↦ E ∣ A), (Polynomial.polyNorm A : ℝ)⁻¹ := by
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hdvd : E ∣ A
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
    · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero]
  rw [hswap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hEm : E.Monic := ((mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE).1
  rw [sum_monicPolysLe_filter_dvd_inv_polyNorm hEm x]
  by_cases hEx : E.natDegree ≤ x
  · rw [ite_eq_left hEx, ite_eq_left hEx]; ring
  · rw [ite_eq_right hEx, ite_eq_right hEx, mul_zero]

/-- **Exact Möbius divisor expansion**: for monic `R : Fq[X]` with `IsCoprime R H` and `x : ℕ`,
`coprimeHarmonicSum H R x` equals
`∑ E ∈ (monicDivisors R).filter (fun E ↦ E.natDegree ≤ x), (μ(E) / |E|) * (x - deg(E) + 1)`. -/
theorem coprimeHarmonicSum_eq_sum_filter_monicDivisors {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) (x : ℕ) :
    coprimeHarmonicSum H R x =
      ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ E.natDegree ≤ x),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1) := by
  rw [coprimeHarmonicSum_eq_of_isCoprime hcop,
    coprimeHarmonicSum_one_left_eq_sum_filter_monicDivisors hR]

/-- Exact evaluation of the full linear Möbius divisor sum over `Polynomial.monicDivisors R` via
Euler-product and logarithmic-derivative identities. -/
theorem sum_monicDivisors_polyMoebius_div_polyNorm_mul_sub_add_one {R : Fq[X]} (hR : R.Monic)
    (x : ℕ) :
    ∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1) =
      ((x : ℝ) + 1) * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) +
        ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) := by
  have hsplit : ∀ E ∈ Polynomial.monicDivisors R,
      (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1) =
        ((x : ℝ) + 1) * ((polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ)) -
          (polyMoebius E : ℝ) * (E.natDegree : ℝ) / (Polynomial.polyNorm E : ℝ) :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_monicDivisors_polyMoebius_div_polyNorm hR,
    sum_monicDivisors_polyMoebius_mul_natDegree_div_polyNorm hR]
  ring

/-- Splitting `coprimeHarmonicSum H R x` into the full Möbius divisor sum minus the high-degree
divisor tail `x < E.natDegree`. -/
theorem coprimeHarmonicSum_eq_full_sub_tail {H R : Fq[X]} (hR : R.Monic) (hcop : IsCoprime R H)
    (x : ℕ) :
    coprimeHarmonicSum H R x =
      (∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) *
          ((x : ℝ) - (E.natDegree : ℝ) + 1)) -
      ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) *
          ((x : ℝ) - (E.natDegree : ℝ) + 1) := by
  rw [coprimeHarmonicSum_eq_sum_filter_monicDivisors hR hcop]
  have hpart := Finset.sum_filter_add_sum_filter_not (Polynomial.monicDivisors R)
    (fun E : Fq[X] ↦ E.natDegree ≤ x)
    (fun E ↦ (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) *
      ((x : ℝ) - (E.natDegree : ℝ) + 1))
  have hnot : (Polynomial.monicDivisors R).filter (fun E : Fq[X] ↦ ¬ E.natDegree ≤ x) =
      (Polynomial.monicDivisors R).filter (fun E : Fq[X] ↦ x < E.natDegree) := by
    ext E; simp [not_le]
  rw [hnot] at hpart
  linarith

/-- Exact decomposition of `coprimeHarmonicSum H R x` into its main term, prime-divisor sum shift,
and high-degree divisor tail. -/
theorem coprimeHarmonicSum_eq_main_add_prime_sum_sub_tail {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) (x : ℕ) :
    coprimeHarmonicSum H R x =
      ((x : ℝ) + 1) * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) +
        ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          (∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)) -
      ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) *
          ((x : ℝ) - (E.natDegree : ℝ) + 1) := by
  rw [coprimeHarmonicSum_eq_full_sub_tail hR hcop,
    sum_monicDivisors_polyMoebius_div_polyNorm_mul_sub_add_one hR]

omit [Finite Fq] in
/-- The high-degree divisor tail `x < E.natDegree` vanishes whenever `R.natDegree ≤ x + 1`, since
the only possible divisor degree above `x` is `x + 1`, where `(x : ℝ) - (E.natDegree : ℝ) + 1 = 0`.
-/
theorem sum_filter_gt_monicDivisors_eq_zero_of_le_succ {R : Fq[X]} (hR : R.Monic) {x : ℕ}
    (hRx : R.natDegree ≤ x + 1) :
    ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1) =
      0 := by
  refine Finset.sum_eq_zero fun E hE ↦ ?_
  obtain ⟨hEmem, hgt⟩ := Finset.mem_filter.mp hE
  have hdvd : E ∣ R := ((mem_monicDivisors_of_ne_zero hR.ne_zero).mp hEmem).2
  have hle : E.natDegree ≤ R.natDegree := Polynomial.natDegree_le_of_dvd hdvd hR.ne_zero
  have heq : E.natDegree = x + 1 := by omega
  rw [heq, Nat.cast_add, Nat.cast_one]; ring

omit [Finite Fq] in
/-- Specialization of `sum_filter_gt_monicDivisors_eq_zero_of_le_succ` when `R.natDegree ≤ x`. -/
theorem sum_filter_gt_monicDivisors_eq_zero_of_le {R : Fq[X]} (hR : R.Monic) {x : ℕ}
    (hRx : R.natDegree ≤ x) :
    ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1) =
      0 :=
  sum_filter_gt_monicDivisors_eq_zero_of_le_succ hR (Nat.le_succ_of_le hRx)

/-- Exact closed-form evaluation of `coprimeHarmonicSum H R x` whenever `R.natDegree ≤ x + 1` and
`IsCoprime R H`. -/
theorem coprimeHarmonicSum_eq_of_le_succ {H R : Fq[X]} (hR : R.Monic) (hcop : IsCoprime R H)
    {x : ℕ} (hRx : R.natDegree ≤ x + 1) :
    coprimeHarmonicSum H R x =
      ((x : ℝ) + 1) * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) +
        ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) := by
  rw [coprimeHarmonicSum_eq_main_add_prime_sum_sub_tail hR hcop,
    sum_filter_gt_monicDivisors_eq_zero_of_le_succ hR hRx, sub_zero]

/-- Exact closed-form evaluation of `coprimeHarmonicSum H R x` whenever `R.natDegree ≤ x` and
`IsCoprime R H`. -/
theorem coprimeHarmonicSum_eq_of_le {H R : Fq[X]} (hR : R.Monic) (hcop : IsCoprime R H)
    {x : ℕ} (hRx : R.natDegree ≤ x) :
    coprimeHarmonicSum H R x =
      ((x : ℝ) + 1) * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) +
        ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) :=
  coprimeHarmonicSum_eq_of_le_succ hR hcop (Nat.le_succ_of_le hRx)

private theorem nat_le_pow_of_two_le {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : k ≤ q ^ k :=
  (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hq k)

/-- **Sharp high-degree divisor tail bound**: for any monic `R : Fq[X]` and `x : ℕ`,
`|∑ E ∈ (monicDivisors R).filter (fun E ↦ x < E.natDegree), (μ(E) / |E|) * (x - deg(E) + 1)|`
is bounded by `2 ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ) - 1)`. -/
theorem abs_sum_filter_gt_monicDivisors_le {R : Fq[X]} (hR : R.Monic) (x : ℕ) :
    |∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1)| ≤
      (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ) - 1) := by
  let q := Nat.card Fq
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrpow_eq : (q : ℝ) ^ (-(x : ℝ) - 1) = ((q : ℝ) ^ (x + 1))⁻¹ := by
    have hexp : -(x : ℝ) - 1 = -(((x + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
  have hterm : ∀ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
      |(polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1)| ≤
        |(polyMoebius E : ℝ)| * (q : ℝ) ^ (-(x : ℝ) - 1) := by
    intro E hE
    obtain ⟨hEmem, hgt⟩ := Finset.mem_filter.mp hE
    have hEm : E.Monic := ((mem_monicDivisors_of_ne_zero hR.ne_zero).mp hEmem).1
    let k := E.natDegree - (x + 1)
    have hdeg : E.natDegree = x + 1 + k := by omega
    have hk_le : (k : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast nat_le_pow_of_two_le hq2 k
    have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_pos k
    have hqx_pos : (0 : ℝ) < (q : ℝ) ^ (x + 1) := pow_pos hq_pos (x + 1)
    have hN_eq : (Polynomial.polyNorm E : ℝ) = (q : ℝ) ^ (x + 1) * (q : ℝ) ^ k := by
      rw [hEm.polyNorm, hdeg, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have habs_lin : |(x : ℝ) - (E.natDegree : ℝ) + 1| = (k : ℝ) := by
      rw [hdeg, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have : (x : ℝ) - ((x : ℝ) + 1 + (k : ℝ)) + 1 = -(k : ℝ) := by ring
      rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [abs_mul, abs_div, hN_eq, abs_of_pos (mul_pos hqx_pos hqk_pos), habs_lin, hrpow_eq]
    have hfrac : (k : ℝ) / ((q : ℝ) ^ (x + 1) * (q : ℝ) ^ k) ≤ ((q : ℝ) ^ (x + 1))⁻¹ := by
      calc (k : ℝ) / ((q : ℝ) ^ (x + 1) * (q : ℝ) ^ k)
        _ ≤ (q : ℝ) ^ k / ((q : ℝ) ^ (x + 1) * (q : ℝ) ^ k) :=
            div_le_div_of_nonneg_right hk_le (mul_pos hqx_pos hqk_pos).le
        _ = ((q : ℝ) ^ (x + 1))⁻¹ := by field_simp [hqx_pos.ne', hqk_pos.ne']
    calc |(polyMoebius E : ℝ)| / ((q : ℝ) ^ (x + 1) * (q : ℝ) ^ k) * (k : ℝ)
      _ = |(polyMoebius E : ℝ)| * ((k : ℝ) / ((q : ℝ) ^ (x + 1) * (q : ℝ) ^ k)) := by ring
      _ ≤ |(polyMoebius E : ℝ)| * ((q : ℝ) ^ (x + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq_pos.le _)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ abs_nonneg _).trans (sum_monicDivisors_abs_polyMoebius_real hR).le

/-- Weakened form of `abs_sum_filter_gt_monicDivisors_le` with `(Nat.card Fq : ℝ) ^ (-(x : ℝ))`. -/
theorem abs_sum_filter_gt_monicDivisors_le_neg_rpow {R : Fq[X]} (hR : R.Monic) (x : ℕ) :
    |∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) * ((x : ℝ) - (E.natDegree : ℝ) + 1)| ≤
      (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Finite.one_lt_card (α := Fq)))
  refine (abs_sum_filter_gt_monicDivisors_le hR x).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg two_pos.le _))
  exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)

end MoebiusExpansion

/-! ### 3. Sharp Asymptotic Bounds for the Coprime Monic Harmonic Sum -/

section AsymptoticBounds

variable {Fq : Type*} [Field Fq] [Finite Fq]

private theorem sum_deg_div_polyNorm_sub_one_nonneg {R : Fq[X]} (hR : R.Monic) :
    0 ≤ ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) :=
  Finset.sum_nonneg fun P hP ↦ by
    have hPi := ((mem_monicIrredDivisors hR.ne_zero).mp hP).2.1
    have hN2 : (2 : ℝ) ≤ (Polynomial.polyNorm P : ℝ) :=
      by exact_mod_cast Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem polyTotient_div_polyNorm_bounds {R : Fq[X]} (hR : R.Monic) :
    0 ≤ (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) ∧
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) ≤ 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hR.ne_zero))).mpr
      (by exact_mod_cast Polynomial.polyTotient_le_polyNorm R)⟩

/-- Bound on the constant-plus-prime-divisor shift term in the Möbius expansion for any monic
`R : Fq[X]`. -/
private theorem totient_div_norm_mul_one_add_prime_sum_le_log_add_two {R : Fq[X]} (hR : R.Monic) :
    |(Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) *
        (1 + ∑ P ∈ monicIrredDivisors R,
          (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1))| ≤
      11 * Real.log ((polyOmega R : ℝ) + 2) := by
  let S := ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)
  have hS_nn : 0 ≤ S := sum_deg_div_polyNorm_sub_one_nonneg hR
  obtain ⟨hφ_nn, hφ_le1⟩ := polyTotient_div_polyNorm_bounds hR
  rw [abs_of_nonneg (mul_nonneg hφ_nn (by linarith))]
  have hprod_le : (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (1 + S) ≤ 1 + S :=
    (mul_le_mul_of_nonneg_right hφ_le1 (by linarith)).trans_eq (one_mul _)
  have hS_le : S ≤ 9 * Real.log ((polyOmega R : ℝ) + 2) :=
    sum_deg_div_polyNorm_sub_one_le_log_add_two hR
  have hlog_ge : Real.log 2 ≤ Real.log ((polyOmega R : ℝ) + 2) :=
    Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (polyOmega R)])
  have h1_le : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- Bound on the constant-plus-prime-divisor shift term when `2 ≤ polyOmega R`. -/
private theorem totient_div_norm_mul_one_add_prime_sum_le_log_of_two_le {R : Fq[X]} (hR : R.Monic)
    (hω : 2 ≤ polyOmega R) :
    |(Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) *
        (1 + ∑ P ∈ monicIrredDivisors R,
          (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1))| ≤
      11 * Real.log (polyOmega R : ℝ) := by
  let S := ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)
  have hS_nn : 0 ≤ S := sum_deg_div_polyNorm_sub_one_nonneg hR
  obtain ⟨hφ_nn, hφ_le1⟩ := polyTotient_div_polyNorm_bounds hR
  rw [abs_of_nonneg (mul_nonneg hφ_nn (by linarith))]
  have hprod_le : (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (1 + S) ≤ 1 + S :=
    (mul_le_mul_of_nonneg_right hφ_le1 (by linarith)).trans_eq (one_mul _)
  have hS_le : S ≤ 9 * Real.log (polyOmega R : ℝ) :=
    sum_deg_div_polyNorm_sub_one_le_log_of_two_le hR hω
  have hlog_ge : Real.log 2 ≤ Real.log (polyOmega R : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hω)
  have h1_le : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- **High-cutoff asymptotic bound (`R.natDegree ≤ x + 1`)**: for monic `R : Fq[X]` with
`IsCoprime R H` and `R.natDegree ≤ x + 1`,
`|coprimeHarmonicSum H R x - (φ(R) / |R|) * x| ≤ 11 * log(ω(R) + 2)`. -/
theorem abs_coprimeHarmonicSum_sub_le_of_le_succ {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) {x : ℕ} (hRx : R.natDegree ≤ x + 1) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log ((polyOmega R : ℝ) + 2) := by
  have heq : coprimeHarmonicSum H R x -
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ) =
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) *
        (1 + ∑ P ∈ monicIrredDivisors R,
          (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)) := by
    rw [coprimeHarmonicSum_eq_of_le_succ hR hcop hRx]; ring
  rw [heq]
  exact totient_div_norm_mul_one_add_prime_sum_le_log_add_two hR

/-- **High-cutoff asymptotic bound (`R.natDegree ≤ x`)**: for monic `R : Fq[X]` with
`IsCoprime R H` and `R.natDegree ≤ x`,
`|coprimeHarmonicSum H R x - (φ(R) / |R|) * x| ≤ 11 * log(ω(R) + 2)`. -/
theorem abs_coprimeHarmonicSum_sub_le_of_le {H R : Fq[X]} (hR : R.Monic) (hcop : IsCoprime R H)
    {x : ℕ} (hRx : R.natDegree ≤ x) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log ((polyOmega R : ℝ) + 2) :=
  abs_coprimeHarmonicSum_sub_le_of_le_succ hR hcop (Nat.le_succ_of_le hRx)

/-- **High-cutoff asymptotic bound (`2 ≤ polyOmega R`, `R.natDegree ≤ x + 1`)**: for monic
`R : Fq[X]` with `IsCoprime R H`, `2 ≤ polyOmega R`, and `R.natDegree ≤ x + 1`,
`|coprimeHarmonicSum H R x - (φ(R) / |R|) * x| ≤ 11 * log(ω(R))`. -/
theorem abs_coprimeHarmonicSum_sub_le_log_of_two_le_of_le_succ {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) (hω : 2 ≤ polyOmega R) {x : ℕ} (hRx : R.natDegree ≤ x + 1) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log (polyOmega R : ℝ) := by
  have heq : coprimeHarmonicSum H R x -
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ) =
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) *
        (1 + ∑ P ∈ monicIrredDivisors R,
          (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)) := by
    rw [coprimeHarmonicSum_eq_of_le_succ hR hcop hRx]; ring
  rw [heq]
  exact totient_div_norm_mul_one_add_prime_sum_le_log_of_two_le hR hω

/-- **High-cutoff asymptotic bound (`2 ≤ polyOmega R`, `R.natDegree ≤ x`)**: for monic `R : Fq[X]`
with `IsCoprime R H`, `2 ≤ polyOmega R`, and `R.natDegree ≤ x`,
`|coprimeHarmonicSum H R x - (φ(R) / |R|) * x| ≤ 11 * log(ω(R))`. -/
theorem abs_coprimeHarmonicSum_sub_le_log_of_two_le {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) (hω : 2 ≤ polyOmega R) {x : ℕ} (hRx : R.natDegree ≤ x) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log (polyOmega R : ℝ) :=
  abs_coprimeHarmonicSum_sub_le_log_of_two_le_of_le_succ hR hcop hω (Nat.le_succ_of_le hRx)

/-- **General asymptotic bound for all cutoffs `x : ℕ`**: for monic `R : Fq[X]` with
`IsCoprime R H` and all `x : ℕ`,
`|coprimeHarmonicSum H R x - (φ(R) / |R|) * x|` is bounded by
`11 * log(ω(R) + 2) + 2 ^ ω(R) * (Nat.card Fq : ℝ) ^ (-(x : ℝ) - 1)`. -/
theorem abs_coprimeHarmonicSum_sub_le {H R : Fq[X]} (hR : R.Monic) (hcop : IsCoprime R H)
    (x : ℕ) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log ((polyOmega R : ℝ) + 2) +
        (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ) - 1) := by
  have heq : coprimeHarmonicSum H R x -
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ) =
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) *
        (1 + ∑ P ∈ monicIrredDivisors R,
          (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)) -
      ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) *
          ((x : ℝ) - (E.natDegree : ℝ) + 1) := by
    rw [coprimeHarmonicSum_eq_main_add_prime_sum_sub_tail hR hcop]; ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add
    (totient_div_norm_mul_one_add_prime_sum_le_log_add_two hR)
    (abs_sum_filter_gt_monicDivisors_le hR x))

/-- Companion to `abs_coprimeHarmonicSum_sub_le` using `(Nat.card Fq : ℝ) ^ (-(x : ℝ))` in the
divisor tail term. -/
theorem abs_coprimeHarmonicSum_sub_le_neg_rpow {H R : Fq[X]} (hR : R.Monic) (hcop : IsCoprime R H)
    (x : ℕ) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log ((polyOmega R : ℝ) + 2) +
        (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Finite.one_lt_card (α := Fq)))
  refine (abs_coprimeHarmonicSum_sub_le hR hcop x).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
    (pow_nonneg two_pos.le _)

/-- **General asymptotic bound (`2 ≤ polyOmega R`)** for all cutoffs `x : ℕ` with unshifted
`Real.log (polyOmega R : ℝ)` and `q ^ (-x - 1)` tail. -/
theorem abs_coprimeHarmonicSum_sub_le_of_two_le {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) (hω : 2 ≤ polyOmega R) (x : ℕ) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log (polyOmega R : ℝ) +
        (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ) - 1) := by
  have heq : coprimeHarmonicSum H R x -
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ) =
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) *
        (1 + ∑ P ∈ monicIrredDivisors R,
          (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)) -
      ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) *
          ((x : ℝ) - (E.natDegree : ℝ) + 1) := by
    rw [coprimeHarmonicSum_eq_main_add_prime_sum_sub_tail hR hcop]; ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add
    (totient_div_norm_mul_one_add_prime_sum_le_log_of_two_le hR hω)
    (abs_sum_filter_gt_monicDivisors_le hR x))

/-- Companion to `abs_coprimeHarmonicSum_sub_le_of_two_le` with `(Nat.card Fq : ℝ) ^ (-(x : ℝ))`. -/
theorem abs_coprimeHarmonicSum_sub_le_neg_rpow_of_two_le {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) (hω : 2 ≤ polyOmega R) (x : ℕ) :
    |coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
      11 * Real.log (polyOmega R : ℝ) +
        (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Finite.one_lt_card (α := Fq)))
  refine (abs_coprimeHarmonicSum_sub_le_of_two_le hR hcop hω x).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
    (pow_nonneg two_pos.le _)

/-- Strict degree-cutoff (`monicPolysLt Fq m`) asymptotic bound valid uniformly for all `m : ℕ`
(including `m = 0`), eliminating the `+ 1` constant shift in the Möbius main term. -/
theorem abs_sum_monicPolysLt_filter_inv_polyNorm_sub_le {H R : Fq[X]} (hR : R.Monic)
    (hcop : IsCoprime R H) (m : ℕ)
    [DecidablePred (fun A : Fq[X] ↦ IsCoprime R (A * H))] :
    |(∑ A ∈ (monicPolysLt Fq m).filter (fun A ↦ IsCoprime R (A * H)),
        (Polynomial.polyNorm A : ℝ)⁻¹) -
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (m : ℝ)| ≤
      9 * Real.log ((polyOmega R : ℝ) + 2) +
        (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(m : ℝ)) := by
  rcases m with _ | x
  · simp only [monicPolysLt_zero, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, mul_zero,
      sub_zero, abs_zero, neg_zero, Real.rpow_zero, mul_one]
    have hlog_nn : 0 ≤ Real.log ((polyOmega R : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (polyOmega R)])
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ polyOmega R := pow_nonneg two_pos.le _
    linarith
  · rw [sum_monicPolysLt_succ_filter_inv_polyNorm]
    have heq : coprimeHarmonicSum H R x -
        (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * ((x + 1 : ℕ) : ℝ) =
        ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          (∑ P ∈ monicIrredDivisors R,
            (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)) -
        ∑ E ∈ (Polynomial.monicDivisors R).filter (fun E ↦ x < E.natDegree),
          (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) *
            ((x : ℝ) - (E.natDegree : ℝ) + 1) := by
      rw [coprimeHarmonicSum_eq_main_add_prime_sum_sub_tail hR hcop, Nat.cast_add, Nat.cast_one]
      ring
    rw [heq]
    have hS_nn := sum_deg_div_polyNorm_sub_one_nonneg hR
    obtain ⟨hφ_nn, hφ_le1⟩ := polyTotient_div_polyNorm_bounds hR
    have hfirst :
        |((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ∑ P ∈ monicIrredDivisors R,
            (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)| ≤
          9 * Real.log ((polyOmega R : ℝ) + 2) := by
      rw [abs_of_nonneg (mul_nonneg hφ_nn hS_nn)]
      exact ((mul_le_mul_of_nonneg_right hφ_le1 hS_nn).trans_eq (one_mul _)).trans
        (sum_deg_div_polyNorm_sub_one_le_log_add_two hR)
    have hexp : -(((x + 1 : ℕ) : ℝ)) = -(x : ℝ) - 1 := by push_cast; ring
    rw [hexp]
    exact (abs_sub _ _).trans (add_le_add hfirst (abs_sum_filter_gt_monicDivisors_le hR x))

end AsymptoticBounds

section ExistentialBounds

/-- Universal big-$O$ form of the repaired high-cutoff coprime harmonic sum estimate. -/
theorem exists_abs_coprimeHarmonicSum_sub_le_of_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Fq : Type*) [Field Fq] [Finite Fq] (H R : Fq[X]) (x : ℕ),
      R.Monic → IsCoprime R H → R.natDegree ≤ x →
      |coprimeHarmonicSum H R x -
          (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
        C * Real.log ((polyOmega R : ℝ) + 2) :=
  ⟨11, by norm_num, fun _ _ _ _ _ _ hR hcop hRx ↦ abs_coprimeHarmonicSum_sub_le_of_le hR hcop hRx⟩

/-- Universal big-$O$ form of the repaired general coprime harmonic sum estimate. -/
theorem exists_abs_coprimeHarmonicSum_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Fq : Type*) [Field Fq] [Finite Fq] (H R : Fq[X]) (x : ℕ),
      R.Monic → IsCoprime R H →
      |coprimeHarmonicSum H R x -
          (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
        C * Real.log ((polyOmega R : ℝ) + 2) +
          (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(x : ℝ) - 1) :=
  ⟨11, by norm_num, fun _ _ _ _ _ x hR hcop ↦ abs_coprimeHarmonicSum_sub_le hR hcop x⟩

end ExistentialBounds

/-! ### 4. Counterexamples Over $\mathbb{F}_3[T]$ to Unrepaired Statements -/

section Counterexamples

private theorem irreducible_of_natDegree_eq_one {Fq : Type*} [Field Fq] {P : Fq[X]}
    (hd : P.natDegree = 1) : Irreducible P := by
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP0)
    have hsum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
    rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha_deg | hb_deg
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg] at ha0 ⊢
      exact (IsUnit.mk0 _ (C_ne_zero.mp ha0)).map C
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg] at hb0 ⊢
      exact (IsUnit.mk0 _ (C_ne_zero.mp hb0)).map C

/-- The finite field `ZMod 3` has odd cardinality `3`. -/
theorem odd_card_zmod_three : Odd (Nat.card (ZMod 3)) := by
  rw [Nat.card_zmod]; exact ⟨1, rfl⟩

/-- Concrete monic twist polynomial `H = X - 1` over `ZMod 3` of degree `1` and norm `3`. -/
noncomputable def counterexampleH : (ZMod 3)[X] := X - 1

/-- Definitional unfolding of `counterexampleH`. -/
theorem counterexampleH_def : counterexampleH = (X - 1 : (ZMod 3)[X]) := rfl

/-- Concrete monic modulus `R = X * (X + 1)` over `ZMod 3` of degree `2`, norm `9`, totient `4`,
and `polyOmega R = 2`. -/
noncomputable def counterexampleR : (ZMod 3)[X] := X * (X + 1)

/-- Definitional unfolding of `counterexampleR`. -/
theorem counterexampleR_def : counterexampleR = (X * (X + 1) : (ZMod 3)[X]) := rfl

private theorem monic_X_add_one_zmod_three : (X + 1 : (ZMod 3)[X]).Monic := by
  simpa using monic_X_add_C (1 : ZMod 3)

private theorem natDegree_X_add_one_zmod_three : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by
  simp

private theorem irreducible_X_add_one_zmod_three : Irreducible (X + 1 : (ZMod 3)[X]) :=
  irreducible_of_natDegree_eq_one natDegree_X_add_one_zmod_three

private theorem isCoprime_X_X_add_one_zmod_three :
    IsCoprime (X : (ZMod 3)[X]) (X + 1) :=
  ⟨-1, 1, by ring⟩

/-- `counterexampleH` is monic. -/
theorem monic_counterexampleH : counterexampleH.Monic := by
  rw [counterexampleH_def]; simpa using monic_X_sub_C (1 : ZMod 3)

/-- `counterexampleH` has degree `1`. -/
@[simp, grind =]
theorem natDegree_counterexampleH : counterexampleH.natDegree = 1 := by
  rw [counterexampleH_def]; simpa using natDegree_X_sub_C (1 : ZMod 3)

/-- `counterexampleH` has polynomial norm `3`. -/
@[simp, grind =]
theorem polyNorm_counterexampleH : Polynomial.polyNorm counterexampleH = 3 := by
  rw [monic_counterexampleH.polyNorm, natDegree_counterexampleH, Nat.card_zmod, pow_one]

/-- `counterexampleR` is monic. -/
theorem monic_counterexampleR : counterexampleR.Monic := by
  rw [counterexampleR_def]; exact monic_X.mul monic_X_add_one_zmod_three

/-- `counterexampleR` has degree `2`. -/
@[simp, grind =]
theorem natDegree_counterexampleR : counterexampleR.natDegree = 2 := by
  rw [counterexampleR_def, monic_X.natDegree_mul monic_X_add_one_zmod_three, natDegree_X,
    natDegree_X_add_one_zmod_three]

/-- Strict degree inequality `counterexampleH.natDegree < counterexampleR.natDegree`. -/
theorem natDegree_counterexampleH_lt_counterexampleR :
    counterexampleH.natDegree < counterexampleR.natDegree := by
  simp

/-- `counterexampleR` has polynomial norm `9`. -/
@[simp, grind =]
theorem polyNorm_counterexampleR : Polynomial.polyNorm counterexampleR = 9 := by
  rw [monic_counterexampleR.polyNorm, natDegree_counterexampleR, Nat.card_zmod]; norm_num

/-- `counterexampleR` has polynomial Euler totient `4`. -/
@[simp, grind =]
theorem polyTotient_counterexampleR : Polynomial.polyTotient counterexampleR = 4 := by
  rw [counterexampleR_def,
    Polynomial.polyTotient_mul_of_isCoprime isCoprime_X_X_add_one_zmod_three,
    Polynomial.polyTotient_irreducible irreducible_X,
    Polynomial.polyTotient_irreducible irreducible_X_add_one_zmod_three,
    Polynomial.polyNorm_X, monic_X_add_one_zmod_three.polyNorm,
    natDegree_X_add_one_zmod_three, Nat.card_zmod]
  norm_num

/-- `counterexampleR` and `counterexampleH` are coprime in `(ZMod 3)[X]`. -/
theorem isCoprime_counterexampleR_counterexampleH :
    IsCoprime counterexampleR counterexampleH := by
  rw [counterexampleR_def, counterexampleH_def]
  refine IsCoprime.mul_left ⟨1, -1, by ring⟩ ⟨2, -2, ?_⟩
  have hring : (2 : (ZMod 3)[X]) * (X + 1) + (-2) * (X - 1) = (4 : (ZMod 3)[X]) := by ring
  have h4 : (4 : (ZMod 3)[X]) = 1 := by
    rw [← map_ofNat C 4, show (4 : ZMod 3) = 1 by decide, C_1]
  rw [hring, h4]

/-- `counterexampleR` is squarefree in `(ZMod 3)[X]`. -/
theorem squarefree_counterexampleR : Squarefree counterexampleR := by
  rw [counterexampleR_def, squarefree_mul_iff]
  exact ⟨isRelPrime_iff_isCoprime.mpr isCoprime_X_X_add_one_zmod_three,
    irreducible_X.squarefree, irreducible_X_add_one_zmod_three.squarefree⟩

/-- `counterexampleR` has `polyOmega counterexampleR = 2` distinct monic irreducible factors. -/
@[simp, grind =]
theorem polyOmega_counterexampleR : polyOmega counterexampleR = 2 := by
  rw [counterexampleR_def,
    polyOmega_mul_of_isCoprime X_ne_zero monic_X_add_one_zmod_three.ne_zero
      isCoprime_X_X_add_one_zmod_three,
    polyOmega_of_irreducible irreducible_X,
    polyOmega_of_irreducible irreducible_X_add_one_zmod_three]

/-- `2 ≤ polyOmega counterexampleR`. -/
theorem two_le_polyOmega_counterexampleR : 2 ≤ polyOmega counterexampleR := by
  simp

/-- **Counterexample over $\mathbb{F}_3[T]$ to the unrepaired main-term factor $|H|$**: for
`H = counterexampleH = X - 1` and `R = counterexampleR = X * (X + 1)` over `ZMod 3` (`q = 3` odd,
`H.Monic`, `R.Monic`, `H.natDegree = 1 < 2 = R.natDegree`, `IsCoprime R H`, `Squarefree R`,
`polyOmega R = 2`), no constant `C : ℝ` can bound
`|coprimeHarmonicSum H R x - |H| * (φ(R) / |R|) * (x + deg(H))|` by `C * (|H| * log(ω(R)))`
for all `x ≥ 1` with `R.natDegree - H.natDegree ≤ x`. -/
theorem not_exists_maintermlemma_unrepaired :
    ¬ ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
      counterexampleR.natDegree - counterexampleH.natDegree ≤ x →
      |coprimeHarmonicSum counterexampleH counterexampleR x -
          (Polynomial.polyNorm counterexampleH : ℝ) *
            ((Polynomial.polyTotient counterexampleR : ℝ) /
              (Polynomial.polyNorm counterexampleR : ℝ)) *
            ((x : ℝ) + (counterexampleH.natDegree : ℝ))| ≤
        C * ((Polynomial.polyNorm counterexampleH : ℝ) *
          Real.log (polyOmega counterexampleR : ℝ)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 (C * (3 * Real.log 2))
  let x : ℕ := max 2 (⌈3 * B⌉₊ + 1)
  have hx1 : 1 ≤ x := by omega
  have hx_cut : counterexampleR.natDegree - counterexampleH.natDegree ≤ x := by
    rw [natDegree_counterexampleR, natDegree_counterexampleH]; omega
  have hbound := hC x hx1 hx_cut
  rw [polyNorm_counterexampleH, polyTotient_counterexampleR, polyNorm_counterexampleR,
    natDegree_counterexampleH, polyOmega_counterexampleR] at hbound
  push_cast at hbound
  have hle_B : |coprimeHarmonicSum counterexampleH counterexampleR x -
      3 * (4 / 9) * ((x : ℝ) + 1)| ≤ B := hbound.trans (le_max_right 0 _)
  have hsum_le : coprimeHarmonicSum counterexampleH counterexampleR x ≤ (x : ℝ) + 1 :=
    coprimeHarmonicSum_le_add_one counterexampleH counterexampleR x
  have hgap : ((x : ℝ) + 1) / 3 ≤
      |coprimeHarmonicSum counterexampleH counterexampleR x - 3 * (4 / 9) * ((x : ℝ) + 1)| := by
    have hneg := neg_le_abs
      (coprimeHarmonicSum counterexampleH counterexampleR x - 3 * (4 / 9) * ((x : ℝ) + 1))
    linarith
  have hx_ge : 3 * B + 1 ≤ (x : ℝ) := by
    have h1 : 3 * B ≤ (⌈3 * B⌉₊ : ℝ) := Nat.le_ceil (3 * B)
    have h2 : ((⌈3 * B⌉₊ + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_max_right 2 _
    push_cast at h2; linarith
  linarith

/-- Self-contained existential statement of the $\mathbb{F}_3[T]$ counterexample bundling odd field
cardinality and all standing and local hypotheses (`H.Monic`, `R.Monic`, `1 ≤ H.natDegree`,
`H.natDegree < R.natDegree`, `IsCoprime R H`, `Squarefree R`, `2 ≤ polyOmega R`). -/
theorem exists_counterexample_maintermlemma_unrepaired :
    Odd (Nat.card (ZMod 3)) ∧
    ∃ H R : (ZMod 3)[X],
      H.Monic ∧ R.Monic ∧ 1 ≤ H.natDegree ∧ H.natDegree < R.natDegree ∧
      IsCoprime R H ∧ Squarefree R ∧ 2 ≤ polyOmega R ∧
      ¬ ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x → R.natDegree - H.natDegree ≤ x →
        |coprimeHarmonicSum H R x -
            (Polynomial.polyNorm H : ℝ) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((x : ℝ) + (H.natDegree : ℝ))| ≤
          C * ((Polynomial.polyNorm H : ℝ) * Real.log (polyOmega R : ℝ)) :=
  ⟨odd_card_zmod_three, counterexampleH, counterexampleR, monic_counterexampleH,
    monic_counterexampleR, by simp, natDegree_counterexampleH_lt_counterexampleR,
    isCoprime_counterexampleR_counterexampleH, squarefree_counterexampleR,
    two_le_polyOmega_counterexampleR, not_exists_maintermlemma_unrepaired⟩

/-- **Sharpness of `IsCoprime R H`**: for `H = X` and `R = X * (X + 1)` over `ZMod 3` (`H.Monic`,
`R.Monic`, `H.natDegree = 1 < 2 = R.natDegree`, `polyOmega R = 2`, `¬ IsCoprime R H`),
`coprimeHarmonicSum H R x = 0` for all `x`, so even the repaired main term `(φ(R) / |R|) * x`
diverges linearly without `IsCoprime R H`. -/
theorem not_exists_const_coprimeHarmonicSum_without_isCoprime :
    ∃ H R : (ZMod 3)[X],
      H.Monic ∧ R.Monic ∧ H.natDegree < R.natDegree ∧ 2 ≤ polyOmega R ∧
      ¬ ∃ C : ℝ, ∀ x : ℕ, R.natDegree ≤ x →
        |coprimeHarmonicSum H R x -
            (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
          C * Real.log (polyOmega R : ℝ) := by
  refine ⟨X, counterexampleR, monic_X, monic_counterexampleR, by simp,
    two_le_polyOmega_counterexampleR, ?_⟩
  rintro ⟨C, hC⟩
  have hncop : ¬ IsCoprime counterexampleR (X : (ZMod 3)[X]) := fun hcop ↦ by
    have hdvd : (X : (ZMod 3)[X]) ∣ counterexampleR := by
      rw [counterexampleR_def]; exact dvd_mul_right X (X + 1)
    exact irreducible_X.not_isUnit (isCoprime_self.mp (isCoprime_of_dvd_of_dvd hcop hdvd dvd_rfl))
  let B : ℝ := max 0 (C * Real.log 2)
  let x : ℕ := max 2 (⌈(9 / 4 : ℝ) * B⌉₊ + 1)
  have hx : counterexampleR.natDegree ≤ x := by rw [natDegree_counterexampleR]; omega
  have hbound := hC x hx
  rw [coprimeHarmonicSum_eq_zero_of_not_isCoprime hncop, polyTotient_counterexampleR,
    polyNorm_counterexampleR, polyOmega_counterexampleR, zero_sub, abs_neg] at hbound
  push_cast at hbound
  have hle_B : |(4 / 9 : ℝ) * (x : ℝ)| ≤ B := hbound.trans (le_max_right 0 _)
  rw [abs_of_nonneg (by positivity)] at hle_B
  have hx_ge : (9 / 4 : ℝ) * B + 1 ≤ (x : ℝ) := by
    have h1 : (9 / 4 : ℝ) * B ≤ (⌈(9 / 4 : ℝ) * B⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(9 / 4 : ℝ) * B⌉₊ + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_max_right 2 _
    push_cast at h2; linarith
  linarith

/-- **Sharpness of `log(ω(R) + 2)` at `ω(R) = 1`**: for `H = X - 1` and `R = X ^ 2` over `ZMod 3`
(`H.Monic`, `R.Monic`, `H.natDegree = 1 < 2 = R.natDegree`, `IsCoprime R H`, `polyOmega R = 1`),
`coprimeHarmonicSum H R x - (φ(R) / |R|) * x = 1` for all `x ≥ 1`, refuting any bound by
`C * Real.log (polyOmega R : ℝ)`. -/
theorem not_exists_const_coprimeHarmonicSum_log_polyOmega_one :
    ∃ H R : (ZMod 3)[X],
      H.Monic ∧ R.Monic ∧ H.natDegree < R.natDegree ∧ IsCoprime R H ∧ polyOmega R = 1 ∧
      ¬ ∃ C : ℝ, ∀ x : ℕ, R.natDegree ≤ x →
        |coprimeHarmonicSum H R x -
            (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) * (x : ℝ)| ≤
          C * Real.log (polyOmega R : ℝ) := by
  have hR_m : ((X : (ZMod 3)[X]) ^ 2).Monic := monic_X.pow 2
  have hR_deg : ((X : (ZMod 3)[X]) ^ 2).natDegree = 2 := natDegree_X_pow (R := ZMod 3) 2
  have hcop : IsCoprime ((X : (ZMod 3)[X]) ^ 2) counterexampleH := by
    rw [counterexampleH_def]
    exact IsCoprime.pow_left ⟨1, -1, by ring⟩
  have hω : polyOmega ((X : (ZMod 3)[X]) ^ 2) = 1 :=
    polyOmega_prime_pow irreducible_X (by omega)
  refine ⟨counterexampleH, X ^ 2, monic_counterexampleH, hR_m, by simp [hR_deg], hcop, hω, ?_⟩
  rintro ⟨C, hC⟩
  have hbound := hC 2 (by omega)
  rw [coprimeHarmonicSum_eq_of_le hR_m hcop (by omega),
    monicIrredDivisors_monic_irreducible_pow monic_X irreducible_X (by omega),
    Finset.sum_singleton, Polynomial.polyTotient_prime_pow irreducible_X (by omega),
    Polynomial.polyNorm_pow, Polynomial.polyNorm_X, natDegree_X, Nat.card_zmod, hω] at hbound
  norm_num at hbound

end Counterexamples

end Papers.arxiv_2306_08493
