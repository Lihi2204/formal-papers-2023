module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "On a
   Weighted Series of the Hurwitz Zeta Function", arXiv:2302.01865,
   https://arxiv.org/abs/2302.01865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01865.ConvergenceAndPolynomials

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Closed-Form Evaluations of Weighted Hurwitz Zeta Series

This module proves the two main theorems and the $x = 0$ Riemann zeta specialization of Fox and
Karamchedu (`arXiv:2302.01865`):

- `weightedHurwitzPlus_eq`: Theorem 3 (`thm:nonalternatingcase`), expressing
  $\mathcal{Z}_+(s, a, x)$ as a finite combination of Hurwitz zeta values weighted by Bernoulli
  polynomials and Bernoulli numbers;
- `weightedHurwitzPlus_zero_eq`: specialization at $x = 0$, reducing $\mathcal{Z}_+(s, a, 0) =
  \sum_{k \ge 1} k^a \zeta(s, k)$ to a finite combination of Riemann zeta values;
- `weightedHurwitzMinus_eq`: Theorem 4 (`thm:alternatingcase`, repaired to $\lambda = 1/2$),
  expressing $\mathcal{Z}_-(s, a, x)$ as a finite combination of Hurwitz and Lerch zeta values
  weighted by Euler polynomials and Euler numbers;
- `weightedHurwitzMinus_literal_lerch_neg_one_ne`,
  `dirichlet_hurwitz_euler_literal_lerch_neg_one_ne`: concrete counterexamples at $a = 0, x = 0,
  s = 3$ showing that the literal parameter $\lambda = -1$ in Theorem 4 (`thm:alternatingcase`)
  and Lemma 7 (`lem:DirichletSeriesEuler`) differs from the true value;
- `norm_sum_hurwitzZetaReal_lt`: strict Weierstrass M-test partial-sum bound (`eq:Mtest`);
- `weightedHurwitzPlus_im_eq_zero`, `weightedHurwitzPlus_ofReal_eq_re`: real-valuedness of
  $\mathcal{Z}_+(s, a, x)$ for real $s > a + 2$;
- `weightedHurwitzPlus_eq_sum_paris`, `weightedHurwitzMinus_eq_sum_paris`: binomial expansion of
  $\mathcal{Z}_\pm(s, a, x)$ in terms of Paris' sums (`eq:parissum`).

## Source correspondence (`Hurwitz.tex`, `arXiv:2302.01865`)

- Section 1, Eq. `\label{eq:Mtest}` (line 153): `norm_sum_hurwitzZetaReal_lt`
- Section 1, Eq. `\label{eq:parissum}` (lines 162, 175–176):
  `weightedHurwitzPlus_eq_sum_paris`, `weightedHurwitzMinus_eq_sum_paris`
- Section 1, Theorem 3 `\label{thm:nonalternatingcase}` (lines 183–189) & Section 2 proof
  (lines 340–366): `weightedHurwitzPlus_eq`
- Section 1, Eq. (lines 200–203): `weightedHurwitzPlus_zero_eq`
- Section 1, Theorem 4 `\label{thm:alternatingcase}` (lines 191–197) & Section 2 proof
  (lines 368–389): `weightedHurwitzMinus_eq`, `weightedHurwitzMinus_literal_lerch_neg_one_ne`
- Section 2, Lemma 7 `\label{lem:DirichletSeriesEuler}` (lines 318–338):
  `dirichlet_hurwitz_euler_literal_lerch_neg_one_ne`

## Formalization notes

- In `Hurwitz.tex` (`arXiv:2302.01865`), Lemma 7 `\label{lem:DirichletSeriesEuler}` (lines 323,
  337) and Theorem 4 `\label{thm:alternatingcase}` (lines 195, 387) write
  $L(-1, s - \ell, x + 1)$ instead of $L(1/2, s - \ell, x + 1)$. At $a = 0, x = 0, s = 3$,
  $L(-1, 3, 1) = \zeta(3)$ gives $\zeta(3)$ for Lemma 7 and $-\zeta(3)$ for Theorem 4, whereas
  the true values are $\frac{3}{4}\zeta(3)$ and $-\frac{7}{8}\zeta(3)$.
-/

public section

open Complex Real Set Filter Finset
open scoped Topology

namespace Papers.arxiv_2302_01865

section MainTheorems

private lemma summable_antidiagonal_sum {f : ℕ × ℕ → ℂ} (hf : Summable f) :
    Summable (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), f (j, m - j)) := by
  have hsig : Summable (fun p : (Σ m : ℕ, ↥(Finset.antidiagonal m)) ↦ f p.2.1) :=
    hf.comp_injective fun ⟨m₁, ⟨q₁, hq₁⟩⟩ ⟨m₂, ⟨q₂, hq₂⟩⟩ h ↦ by
      dsimp only at h
      have hm₁ := Finset.mem_antidiagonal.mp hq₁
      have hm₂ := Finset.mem_antidiagonal.mp hq₂
      subst h hm₁ hm₂
      rfl
  refine hsig.sigma.congr fun m ↦ ?_
  rw [tsum_fintype, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f (j, k)) m]
  exact Finset.sum_coe_sort (Finset.antidiagonal m) f

private lemma summable_hurwitz_term {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
  have hx1 : 0 < x + 1 := by linarith
  refine (hasSum_hurwitzZetaReal hs hx1).summable.congr fun m ↦ ?_
  have harg : (((m : ℝ) + (x + 1) : ℝ) : ℂ) = (((m + 1 : ℕ) : ℝ) + x : ℂ) := by push_cast; ring
  rw [harg]

private lemma tsum_hurwitz_term {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    (∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) = hurwitzZetaReal s (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  rw [hurwitzZetaReal_eq_tsum hs hx1]
  refine tsum_congr fun m ↦ ?_
  have harg : (((m + 1 : ℕ) : ℝ) + x : ℂ) = (((m : ℝ) + (x + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [harg]

private lemma aeval_bernoulli_add_one_eq (a : ℕ) (z : ℂ) :
    Polynomial.aeval (z + 1) (Polynomial.bernoulli a) =
      (a : ℂ) * z ^ (a - 1) + Polynomial.aeval z (Polynomial.bernoulli a) := by
  have hpoly : Polynomial.aeval (z + 1) (Polynomial.bernoulli a) =
      Polynomial.aeval z
        ((Polynomial.bernoulli a).comp (Polynomial.X + Polynomial.C 1)) := by
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
  have hpoly_eq :
      (Polynomial.bernoulli a).comp (Polynomial.X + Polynomial.C 1) =
        Polynomial.C (a : ℚ) * Polynomial.X ^ (a - 1) + Polynomial.bernoulli a := by
    refine Polynomial.funext fun q ↦ ?_
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_pow]
    have hev : ∀ r : ℚ, bernoulliFun a (r : ℝ) = (((Polynomial.bernoulli a).eval r : ℚ) : ℝ) := by
      intro r
      have h1 := ofReal_bernoulliFun_eq_aeval a (r : ℝ)
      have h2 : ((r : ℝ) : ℂ) = algebraMap ℚ ℂ r := by simp
      rw [h2, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h1
      exact Complex.ofReal_injective (by simpa using h1)
    have hr := bernoulliFun_add_one_eq a (q : ℝ)
    have hq1 : ((q : ℝ) + 1) = ((q + 1 : ℚ) : ℝ) := by push_cast; ring
    rw [hq1, hev (q + 1), hev q] at hr
    have hR : (((Polynomial.bernoulli a).eval (q + 1) : ℚ) : ℝ) =
        ((((a : ℚ) * q ^ (a - 1) + (Polynomial.bernoulli a).eval q : ℚ)) : ℝ) := by
      push_cast; exact hr
    exact Rat.cast_injective hR
  rw [hpoly, hpoly_eq, map_add, map_mul, Polynomial.aeval_C, map_natCast, map_pow,
    Polynomial.aeval_X]

private lemma bernoulli_triangle_identity (a m : ℕ) (x : ℝ) :
    Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)) +
        ((a + 1 : ℕ) : ℂ) *
          ∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a =
      ((a + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ a +
        Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli (a + 1)) := by
  have hiter := aeval_bernoulli_nat_add_add_one (a + 1) (m + 1) x
  simp only [Nat.add_sub_cancel, Complex.ofReal_add, Complex.ofReal_one] at hiter
  have hsplit :
      ∑ j ∈ Finset.range (m + 1 + 1), (((j : ℝ) + (x : ℂ)) ^ a) =
        (x : ℂ) ^ a + ∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a := by
    rw [Finset.sum_range_succ' (fun j : ℕ ↦ (((j : ℝ) + (x : ℂ)) ^ a)) (m + 1)]
    simp only [Nat.cast_zero, Complex.ofReal_zero, add_zero, add_comm]
  have hstep0 : Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)) =
      ((a + 1 : ℕ) : ℂ) * (x : ℂ) ^ a +
        Polynomial.aeval (x : ℂ) (Polynomial.bernoulli (a + 1)) := by
    have h := aeval_bernoulli_add_one_eq (a + 1) (x : ℂ)
    simp only [Nat.add_sub_cancel, ← Complex.ofReal_one, ← Complex.ofReal_add] at h
    exact h
  have hstepm : Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.bernoulli (a + 1)) =
      ((a + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ a +
        Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli (a + 1)) := by
    have h := aeval_bernoulli_add_one_eq (a + 1) (((m + 1 : ℕ) : ℝ) + x : ℂ)
    simp only [Nat.add_sub_cancel] at h
    exact h
  rw [hsplit] at hiter
  simp only [Complex.ofReal_add, Complex.ofReal_one] at hstep0 ⊢
  linear_combination hstep0 - hiter + hstepm

/-- Theorem 3 (`thm:nonalternatingcase`): for $a \in \mathbb{N}$, $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > a + 2$, and $x \ge 0$,
$\mathcal{Z}_+(s, a, x) = -\frac{1}{a + 1} B_{a + 1}(x + 1) \zeta(s, x + 1) +
\frac{1}{a + 1} \sum_{j=0}^{a+1} \binom{a + 1}{j} B_j \zeta(s - a + j - 1, x + 1)$. -/
theorem weightedHurwitzPlus_eq {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzPlus s a x =
      -((1 : ℂ) / ((a + 1 : ℕ) : ℂ)) *
          Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)) *
          hurwitzZetaReal s (x + 1) +
        ((1 : ℂ) / ((a + 1 : ℕ) : ℂ)) *
          ∑ j ∈ Finset.range (a + 2),
            ((a + 1).choose j : ℂ) * (bernoulli' j : ℂ) *
              hurwitzZetaReal (s - a + j - 1) (x + 1) := by
  have hs1 : 1 < s.re := by linarith
  have hsa : 1 < (s - (a : ℂ)).re := by simp only [sub_re, natCast_re]; linarith
  have hsum_tri : Summable (fun m : ℕ ↦
      (∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
        (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    have hdiag := summable_antidiagonal_sum (summable_weightedHurwitz_double hs hx)
    refine hdiag.congr fun m ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hden : ((((m - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) =
        (((m + 1 : ℕ) : ℝ) + x : ℂ) := by
      push_cast
      have hsub : ((m - j : ℕ) : ℂ) + (j : ℂ) = (m : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel hjm
      linear_combination hsub
    rw [hden]
  have hsum_pow : Summable (fun m : ℕ ↦
      (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ a / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    refine (summable_hurwitz_term hsa hx).congr fun m ↦ ?_
    have hmk : (((m + 1 : ℕ) : ℝ) + x : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    rw [cpow_sub _ _ hmk, cpow_natCast]
    field_simp [hmk]
  have htsum_pow : (∑' m : ℕ,
      (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ a / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) =
        hurwitzZetaReal (s - a) (x + 1) := by
    rw [← tsum_hurwitz_term hsa hx]
    refine tsum_congr fun m ↦ ?_
    have hmk : (((m + 1 : ℕ) : ℝ) + x : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    rw [cpow_sub _ _ hmk, cpow_natCast]
    field_simp [hmk]
  have hsum_bern : Summable (fun m : ℕ ↦
      Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli (a + 1)) /
        (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    have h := (((summable_hurwitz_term hs1 hx).mul_left
        (Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)))).add
        (hsum_tri.mul_left (((a + 1 : ℕ) : ℂ)))).sub
        (hsum_pow.mul_left (((a + 1 : ℕ) : ℂ)))
    refine h.congr fun m ↦ ?_
    have hid := bernoulli_triangle_identity a m x
    have hdiv := congr_arg (fun z : ℂ ↦ z / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) hid
    rw [add_div, add_div] at hdiv
    simp only [mul_div_assoc']
    linear_combination hdiv
  have hkey :
      Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)) *
          hurwitzZetaReal s (x + 1) +
        ((a + 1 : ℕ) : ℂ) * weightedHurwitzPlus s a x =
      ((a + 1 : ℕ) : ℂ) * hurwitzZetaReal (s - a) (x + 1) +
        ∑' m : ℕ,
          Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli (a + 1)) /
            (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := by
    rw [← tsum_hurwitz_term hs1 hx, weightedHurwitzPlus_eq_tsum_triangular hs hx, ← htsum_pow,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add ((summable_hurwitz_term hs1 hx).mul_left _)
        (hsum_tri.mul_left _),
      ← Summable.tsum_add (hsum_pow.mul_left _) hsum_bern]
    refine tsum_congr fun m ↦ ?_
    have hid := bernoulli_triangle_identity a m x
    have hdiv := congr_arg (fun z : ℂ ↦ z / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) hid
    calc Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)) *
            (1 / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) +
          ((a + 1 : ℕ) : ℂ) *
            ((∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
              (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s)
        = (Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)) +
            ((a + 1 : ℕ) : ℂ) *
              ∑ j ∈ Finset.range (m + 1), (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
            (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := by ring
      _ = (((a + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ a +
            Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli (a + 1))) /
            (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := hdiv
      _ = ((a + 1 : ℕ) : ℂ) *
            ((((m + 1 : ℕ) : ℝ) + x : ℂ) ^ a / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) +
          Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x : ℂ) (Polynomial.bernoulli (a + 1)) /
            (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := by ring
  have hbern := dirichlet_hurwitz_bernoulli (s := s) (a := a + 1) (by push_cast; linarith) hx
  have hexp_a : s - ((a + 1 : ℕ) : ℂ) + 1 = s - (a : ℂ) := by push_cast; ring
  rw [hexp_a] at hbern
  rw [hbern] at hkey
  have ha1 : ((a + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
  have hsolve : weightedHurwitzPlus s a x =
      -((1 : ℂ) / ((a + 1 : ℕ) : ℂ)) *
          Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.bernoulli (a + 1)) *
          hurwitzZetaReal s (x + 1) +
        ((1 : ℂ) / ((a + 1 : ℕ) : ℂ)) *
          ∑ j ∈ Finset.range (a + 2),
            ((a + 1).choose j : ℂ) * (bernoulli' j : ℂ) *
              hurwitzZetaReal (s - ((a + 1 : ℕ) : ℂ) + j) (x + 1) := by
    have hmul := congr_arg (fun z : ℂ ↦ ((1 : ℂ) / ((a + 1 : ℕ) : ℂ)) * z) hkey
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, one_div_mul_cancel ha1, one_mul] at hmul
    linear_combination hmul
  rw [hsolve]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp_j : s - ((a + 1 : ℕ) : ℂ) + (j : ℂ) = s - (a : ℂ) + (j : ℂ) - 1 := by
    push_cast; ring
  rw [hexp_j]

/-- Specialization of Theorem 3 (`thm:nonalternatingcase`) at $x = 0$: for $a \in \mathbb{N}$
and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > a + 2$,
$\mathcal{Z}_+(s, a, 0) = \sum_{k \ge 1} k^a \zeta(s, k) =
\frac{1}{a + 1} \sum_{j=0}^a \binom{a + 1}{j} B_j \zeta(s - a + j - 1)$. -/
theorem weightedHurwitzPlus_zero_eq {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re) :
    weightedHurwitzPlus s a 0 =
      ((1 : ℂ) / ((a + 1 : ℕ) : ℂ)) *
        ∑ j ∈ Finset.range (a + 1),
          ((a + 1).choose j : ℂ) * (bernoulli' j : ℂ) * riemannZeta (s - a + j - 1) := by
  rw [weightedHurwitzPlus_eq hs le_rfl]
  simp only [zero_add, Complex.ofReal_one, hurwitzZetaReal_one]
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hexp : s - (a : ℂ) + ((a + 1 : ℕ) : ℂ) - 1 = s := by push_cast; ring
  have hB1 : Polynomial.aeval (1 : ℂ) (Polynomial.bernoulli (a + 1)) =
      (bernoulli' (a + 1) : ℂ) := by
    have hq : (1 : ℂ) = algebraMap ℚ ℂ 1 := by simp
    rw [hq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Polynomial.bernoulli_eval_one]
    simp only [eq_ratCast]
  rw [hexp, hB1]
  ring

/-- Theorem 4 (`thm:alternatingcase`, repaired to $\lambda = 1/2$): for $a \in \mathbb{N}$,
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > a + 2$, and $x \ge 0$,
$\mathcal{Z}_-(s, a, x) = -\frac{1}{2} E_a(x + 1) \zeta(s, x + 1) -
\sum_{j=0}^a \sum_{\ell=0}^{a-j} \frac{E_j}{2^{a - \ell + 1}} \binom{a}{j} \binom{a - j}{\ell}
L(1/2, s - \ell, x + 1)$. -/
theorem weightedHurwitzMinus_eq {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzMinus s a x =
      -(1 / 2 : ℂ) * Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) *
          hurwitzZetaReal s (x + 1) -
        ∑ j ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (a - j + 1),
          ((eulerNumber j : ℂ) / (2 : ℂ) ^ (a - l + 1)) *
            (a.choose j : ℂ) * ((a - j).choose l : ℂ) *
              lerchZetaPaper (1 / 2) (s - l) (x + 1) := by
  have hs1 : 1 < s.re := by linarith
  have hsum_tri : Summable (fun m : ℕ ↦
      (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
        (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    have hprod_base := summable_weightedHurwitz_double hs hx
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (-1 : ℂ) ^ (p.1 + 1) * (((p.1 + 1 : ℕ) : ℝ) + x : ℂ) ^ a /
          (((p.2 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s) := by
      refine Summable.of_norm_bounded hprod_base.norm fun p ↦ ?_
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]
    refine (summable_antidiagonal_sum hprod).congr fun m ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hden : ((((m - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) =
        (((m + 1 : ℕ) : ℝ) + x : ℂ) := by
      push_cast
      have hsub : ((m - j : ℕ) : ℂ) + (j : ℂ) = (m : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel hjm
      linear_combination hsub
    rw [hden]
  have heuler_num : ∀ m : ℕ,
      Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) -
          2 * ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a =
        (-1 : ℂ) ^ (m + 2) *
            Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.euler a) +
          2 * Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) := by
    intro m
    have hiter := neg_one_pow_mul_aeval_euler_nat_add_add_one a (m + 1) x
    simp only [Complex.ofReal_add, Complex.ofReal_one] at hiter ⊢
    have hpow : (-1 : ℂ) ^ (m + 2) = -((-1 : ℂ) ^ (m + 1)) := by
      rw [pow_succ]; ring
    rw [hpow]
    linear_combination hiter
  have hsum_eul : Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 2) *
        Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.euler a) /
          (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by
    have h := (((summable_hurwitz_term hs1 hx).mul_left
        (Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a))).sub
        (hsum_tri.mul_left 2)).sub
        ((summable_hurwitz_term hs1 hx).mul_left
          (2 * Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a)))
    refine h.congr fun m ↦ ?_
    have hid := heuler_num m
    have hdiv := congr_arg (fun z : ℂ ↦ z / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) hid
    rw [sub_div, add_div] at hdiv
    simp only [mul_div_assoc']
    linear_combination hdiv
  have hkey :
      Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) * hurwitzZetaReal s (x + 1) -
        2 * weightedHurwitzMinus s a x =
      (∑' m : ℕ,
        (-1 : ℂ) ^ (m + 2) *
          Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.euler a) /
            (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) +
        2 * Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) *
          hurwitzZetaReal s (x + 1) := by
    rw [← tsum_hurwitz_term hs1 hx, weightedHurwitzMinus_eq_tsum_triangular hs hx,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_sub ((summable_hurwitz_term hs1 hx).mul_left _) (hsum_tri.mul_left _),
      ← Summable.tsum_add hsum_eul ((summable_hurwitz_term hs1 hx).mul_left _)]
    refine tsum_congr fun m ↦ ?_
    have hid := heuler_num m
    have hdiv := congr_arg (fun z : ℂ ↦ z / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) hid
    calc Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) *
            (1 / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) -
          2 *
            ((∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
              (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s)
        = (Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) -
            2 * ∑ j ∈ Finset.range (m + 1),
              (-1 : ℂ) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + x : ℂ) ^ a) /
            (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := by ring
      _ = ((-1 : ℂ) ^ (m + 2) *
            Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.euler a) +
          2 * Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a)) /
            (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s := hdiv
      _ = (-1 : ℂ) ^ (m + 2) *
            Polynomial.aeval (((m + 1 : ℕ) : ℝ) + x + 1 : ℂ) (Polynomial.euler a) /
              (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s +
          2 * Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) *
            (1 / (((m + 1 : ℕ) : ℝ) + x : ℂ) ^ s) := by ring
  rw [dirichlet_hurwitz_euler hs hx] at hkey
  have hsolve : weightedHurwitzMinus s a x =
      -(1 / 2 : ℂ) * Polynomial.aeval ((x + 1 : ℝ) : ℂ) (Polynomial.euler a) *
          hurwitzZetaReal s (x + 1) -
        (1 / 2 : ℂ) *
          ∑ j ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (a - j + 1),
            ((eulerNumber j : ℂ) / (2 : ℂ) ^ (a - l)) *
              (a.choose j : ℂ) * ((a - j).choose l : ℂ) *
                lerchZetaPaper (1 / 2) (s - l) (x + 1) := by
    linear_combination -(1 / 2 : ℂ) * hkey
  rw [hsolve]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_succ]
  ring

private lemma norm_hurwitzZetaReal_nat_add_one_lt {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {s : ℂ} (hs : 2 + ε < s.re) :
    ‖hurwitzZetaReal s ((k + 1 : ℕ) : ℝ)‖ < hurwitzZetaR (2 + ε) ((k + 1 : ℕ) : ℝ) := by
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hs1 : 1 < s.re := by linarith
  have h2e1 : 1 < 2 + ε := by linarith
  rw [hurwitzZetaReal_eq_tsum hs1 hk, hurwitzZetaR_eq_tsum h2e1 hk]
  let f : ℕ → ℂ := fun m ↦ 1 / (((m : ℝ) + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s
  let g : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (2 + ε)
  have hsum_f : Summable f := (hasSum_hurwitzZetaReal hs1 hk).summable
  have hsum_g : Summable g := (hasSum_hurwitzZetaR h2e1 hk).summable
  have hle : ∀ m : ℕ, ‖f m‖ ≤ g m := by
    intro m
    have hm : 0 < (m : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
    have hm1 : 1 ≤ (m : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    dsimp only [f, g]
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hm]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm _)
      (Real.rpow_le_rpow_of_exponent_le hm1 hs.le)
  have hlt1 : ‖f 1‖ < g 1 := by
    have hm : 0 < ((1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
    have hm1 : 1 < ((1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    dsimp only [f, g]
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hm]
    exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hm _)
      (Real.rpow_lt_rpow_of_exponent_lt hm1 hs)
  refine (norm_tsum_le_tsum_norm hsum_f.norm).trans_lt ?_
  have hsplit_f : (∑' m : ℕ, ‖f m‖) = ‖f 0‖ + (‖f 1‖ + ∑' m : ℕ, ‖f (m + 2)‖) := by
    rw [hsum_f.norm.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum_f.norm).tsum_eq_zero_add]
  have hsplit_g : (∑' m : ℕ, g m) = g 0 + (g 1 + ∑' m : ℕ, g (m + 2)) := by
    rw [hsum_g.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum_g).tsum_eq_zero_add]
  have htail : (∑' m : ℕ, ‖f (m + 2)‖) ≤ ∑' m : ℕ, g (m + 2) :=
    ((summable_nat_add_iff 2).mpr hsum_f.norm).tsum_le_tsum
      (fun m ↦ hle (m + 2)) ((summable_nat_add_iff 2).mpr hsum_g)
  have h0 := hle 0
  linarith

/-- Strict Weierstrass M-test bound (`eq:Mtest`): for every $\epsilon > 0$, integer $n \ge 1$,
and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 2 + \epsilon$,
$\left\|\sum_{k=0}^{n-1} \zeta(s, k + 1)\right\| <
  \sum_{k=0}^{n-1} \zeta(2 + \epsilon, k + 1)$. -/
theorem norm_sum_hurwitzZetaReal_lt {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {s : ℂ} (hs : 2 + ε < s.re) :
    ‖∑ k ∈ Finset.range n, hurwitzZetaReal s ((k + 1 : ℕ) : ℝ)‖ <
      ∑ k ∈ Finset.range n, hurwitzZetaR (2 + ε) ((k + 1 : ℕ) : ℝ) := by
  refine (norm_sum_le _ _).trans_lt ?_
  exact Finset.sum_lt_sum
    (fun k _ ↦ (norm_hurwitzZetaReal_nat_add_one_lt hε k hs).le)
    ⟨0, Finset.mem_range.mpr hn, norm_hurwitzZetaReal_nat_add_one_lt hε 0 hs⟩

/-- For real $s > a + 2$ and $x \ge 0$, $\mathcal{Z}_+(s, a, x)$ has zero imaginary part. -/
theorem weightedHurwitzPlus_im_eq_zero {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {x : ℝ} (hx : 0 ≤ x) :
    (weightedHurwitzPlus (s : ℂ) a x).im = 0 := by
  have hsC : (a : ℝ) + 2 < (s : ℂ).re := by simpa using hs
  have hs1 : 1 < (s : ℂ).re := by linarith
  have hprod := summable_weightedHurwitz_double hsC hx
  have hsum : Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
        hurwitzZetaReal (s : ℂ) (((k + 1 : ℕ) : ℝ) + x)) := by
    have hfib := hprod.hasSum.prod_fiberwise fun k ↦
      (hprod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2).hasSum
    refine hfib.summable.congr fun k ↦ ?_
    have hkx : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
    rw [hurwitzZetaReal_eq_tsum hs1 hkx, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    simp only [div_eq_mul_inv, one_mul, add_assoc]
  rw [weightedHurwitzPlus_def, ← Complex.imCLM_apply, Complex.imCLM.map_tsum hsum]
  suffices h0 : ∀ k : ℕ,
      Complex.imCLM ((((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
        hurwitzZetaReal (s : ℂ) (((k + 1 : ℕ) : ℝ) + x)) = 0 by
    rw [tsum_congr h0, tsum_zero]
  intro k
  have hkx : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
  have hpow : (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a =
      (((((k + 1 : ℕ) : ℝ) + x) ^ a : ℝ) : ℂ) := by
    push_cast; rfl
  have him_hz : (hurwitzZetaReal (s : ℂ) (((k + 1 : ℕ) : ℝ) + x)).im = 0 := by
    rw [hurwitzZetaReal_eq_tsum hs1 hkx, ← Complex.imCLM_apply,
      Complex.imCLM.map_tsum (hasSum_hurwitzZetaReal hs1 hkx).summable]
    suffices h1 : ∀ n : ℕ,
        Complex.imCLM ((1 : ℂ) /
          (((n : ℝ) + (((k + 1 : ℕ) : ℝ) + x) : ℝ) : ℂ) ^ (s : ℂ)) = 0 by
      rw [tsum_congr h1, tsum_zero]
    intro n
    have hpos : 0 < (n : ℝ) + (((k + 1 : ℕ) : ℝ) + x) := by positivity
    have hreal : (1 : ℂ) / (((n : ℝ) + (((k + 1 : ℕ) : ℝ) + x) : ℝ) : ℂ) ^ (s : ℂ) =
        ((1 / ((n : ℝ) + (((k + 1 : ℕ) : ℝ) + x)) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_one, ← Complex.ofReal_div]
    rw [Complex.imCLM_apply, hreal, Complex.ofReal_im]
  rw [Complex.imCLM_apply, hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him_hz]
  ring

/-- For real $s > a + 2$ and $x \ge 0$, $\mathcal{Z}_+(s, a, x)$ equals its real part cast
into $\mathbb{C}$. -/
theorem weightedHurwitzPlus_ofReal_eq_re {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzPlus (s : ℂ) a x = ((weightedHurwitzPlus (s : ℂ) a x).re : ℂ) :=
  Complex.ext rfl (by simp [weightedHurwitzPlus_im_eq_zero hs hx])

private lemma summable_paris_term {s : ℂ} {j a : ℕ} (hja : j ≤ a)
    (hs : (a : ℝ) + 2 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℂ) ^ j * hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) := by
  have hsj : (j : ℝ) + 2 < s.re := by
    linarith [(Nat.cast_le.mpr hja : (j : ℝ) ≤ (a : ℝ))]
  have hprod := summable_weightedHurwitz_double hsj hx
  have hfib := hprod.norm.hasSum.prod_fiberwise fun k ↦
    (hprod.norm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2).hasSum
  refine Summable.of_norm_bounded hfib.summable fun k ↦ ?_
  have hkx : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
  have hs1 : 1 < s.re := by linarith
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + x := by linarith
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ j ≤ (((k + 1 : ℕ) : ℝ) + x) ^ j :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le j
  have hsum_hz := (hasSum_hurwitzZetaReal hs1 hkx).summable
  rw [norm_mul, norm_pow, Complex.norm_natCast, hurwitzZetaReal_eq_tsum hs1 hkx]
  calc ((k + 1 : ℕ) : ℝ) ^ j *
          ‖∑' n : ℕ, 1 / (((n : ℝ) + (((k + 1 : ℕ) : ℝ) + x) : ℝ) : ℂ) ^ s‖
      ≤ (((k + 1 : ℕ) : ℝ) + x) ^ j *
          ∑' n : ℕ, ‖1 / (((n : ℝ) + (((k + 1 : ℕ) : ℝ) + x) : ℝ) : ℂ) ^ s‖ :=
        mul_le_mul hpow_le (norm_tsum_le_tsum_norm hsum_hz.norm) (norm_nonneg _)
          (pow_nonneg hkx.le j)
    _ = ∑' n : ℕ, ‖(((k + 1 : ℕ) : ℝ) + x : ℂ) ^ j /
          (((n : ℝ) + ((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ s‖ := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        have hnum : (((k + 1 : ℕ) : ℝ) + x : ℂ) =
            ((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) := by
          push_cast; rfl
        simp only [div_eq_mul_inv, norm_mul, norm_inv, norm_pow, hnum, Complex.norm_real,
          Real.norm_of_nonneg hkx.le, one_mul, add_assoc]

/-- Binomial decomposition of $\mathcal{Z}_+(s, a, x)$ into Paris' sums (`eq:parissum`):
for $a \in \mathbb{N}$, $x \ge 0$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > a + 2$,
$\mathcal{Z}_+(s, a, x) = \sum_{j=0}^a \binom{a}{j} x^{a - j}
\sum_{k \ge 1} k^j \zeta(s, k + x)$. -/
theorem weightedHurwitzPlus_eq_sum_paris {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzPlus s a x =
      ∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℂ) * (x : ℂ) ^ (a - j) *
          ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ j * hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) := by
  rw [weightedHurwitzPlus_def]
  have hterm : ∀ k : ℕ,
      (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
        hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) =
      ∑ j ∈ Finset.range (a + 1),
        ((a.choose j : ℂ) * (x : ℂ) ^ (a - j)) *
          (((k + 1 : ℕ) : ℂ) ^ j * hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) := by
    intro k
    have hbase : (((k + 1 : ℕ) : ℝ) + x : ℂ) = ((k + 1 : ℕ) : ℂ) + (x : ℂ) := by
      push_cast; rfl
    rw [hbase, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j hj ↦
    (summable_paris_term (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hs hx).mul_left _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left]

/-- Binomial decomposition of $\mathcal{Z}_-(s, a, x)$ into alternating Paris' sums
(`eq:parissum`): for $a \in \mathbb{N}$, $x \ge 0$, and $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > a + 2$,
$\mathcal{Z}_-(s, a, x) = \sum_{j=0}^a \binom{a}{j} x^{a - j}
\sum_{k \ge 1} (-1)^k k^j \zeta(s, k + x)$. -/
theorem weightedHurwitzMinus_eq_sum_paris {s : ℂ} {a : ℕ} (hs : (a : ℝ) + 2 < s.re)
    {x : ℝ} (hx : 0 ≤ x) :
    weightedHurwitzMinus s a x =
      ∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℂ) * (x : ℂ) ^ (a - j) *
          ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ j *
            hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) := by
  rw [weightedHurwitzMinus_def]
  have hsum_alt : ∀ j ∈ Finset.range (a + 1),
      Summable (fun k : ℕ ↦
        (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ j *
          hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) := by
    intro j hj
    have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Summable.of_norm_bounded (summable_paris_term hja hs hx).norm fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul]
  have hterm : ∀ k : ℕ,
      (-1 : ℂ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a *
        hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x) =
      ∑ j ∈ Finset.range (a + 1),
        ((a.choose j : ℂ) * (x : ℂ) ^ (a - j)) *
          ((-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ j *
            hurwitzZetaReal s (((k + 1 : ℕ) : ℝ) + x)) := by
    intro k
    have hbase : (((k + 1 : ℕ) : ℝ) + x : ℂ) = ((k + 1 : ℕ) : ℂ) + (x : ℂ) := by
      push_cast; rfl
    rw [hbase, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j hj ↦ (hsum_alt j hj).mul_left _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left]

end MainTheorems

section AlternatingCounterexample

/-- For $\mathrm{Re}(s) > 1$ and $x > 0$, $L(-1, s, x) = \zeta(s, x)$ because
$e^{2\pi i (-1) n} = 1$ for every $n \in \mathbb{N}$. -/
theorem lerchZetaPaper_neg_one_eq_hurwitzZetaReal {s : ℂ} (hs : 1 < s.re)
    {x : ℝ} (hx : 0 < x) :
    lerchZetaPaper (-1) s x = hurwitzZetaReal s x := by
  rw [(hasSum_lerchZetaPaper (lam := -1) hs hx).tsum_eq.symm, hurwitzZetaReal_eq_tsum hs hx]
  refine tsum_congr fun n ↦ ?_
  have hexp : Complex.exp (2 * (π : ℂ) * I * ((-1 : ℝ) : ℂ) * (n : ℂ)) = 1 := by
    have harg : 2 * (π : ℂ) * I * ((-1 : ℝ) : ℂ) * (n : ℂ) =
        ((-n : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp]

private lemma lerchZetaPaper_half_three_one :
    lerchZetaPaper (1 / 2) 3 1 = (3 / 4 : ℂ) * riemannZeta 3 := by
  have hs1 : (1 : ℝ) < (3 : ℂ).re := by norm_num
  have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  let u₀ : ℕ → ℂ := fun n ↦ 1 / ((n + 1 : ℂ) ^ (3 : ℕ))
  have hsum_alt : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * u₀ n)
      (lerchZetaPaper (1 / 2) 3 1) := by
    refine (hasSum_lerchZetaPaper (lam := 1 / 2) hs1 zero_lt_one).congr_fun fun n ↦ ?_
    have hexp :
        Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
      have harg : 2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) =
          (n : ℂ) * ((π : ℂ) * I) := by push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have harg1 : (((n : ℝ) + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; ring
    dsimp only [u₀]
    rw [hexp, harg1, h3, cpow_natCast, div_eq_mul_inv, one_mul, div_eq_mul_inv]
  have hsum_zeta : HasSum u₀ (riemannZeta 3) := by
    have h0 := hasSum_hurwitzZetaReal hs1 zero_lt_one
    rw [hurwitzZetaReal_one] at h0
    refine h0.congr_fun fun n ↦ ?_
    have harg1 : (((n : ℝ) + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; ring
    dsimp only [u₀]
    rw [harg1, h3, cpow_natCast]
  have hden : ∀ k : ℕ, u₀ (2 * k + 1) = (1 / 8 : ℂ) * u₀ k := by
    intro k
    dsimp only [u₀]
    have hbase : ((2 * k + 1 : ℕ) : ℂ) + 1 = (2 : ℂ) * ((k : ℂ) + 1) := by push_cast; ring
    rw [hbase, mul_pow]
    field_simp
    norm_num
  generalize u₀ = u at hsum_alt hsum_zeta hden
  have heven : HasSum (fun k : ℕ ↦ (1 - (-1 : ℂ) ^ (2 * k)) * u (2 * k)) 0 := by
    refine hasSum_zero.congr_fun fun k ↦ ?_
    simp [pow_mul]
  have hodd :
      HasSum (fun k : ℕ ↦ (1 - (-1 : ℂ) ^ (2 * k + 1)) * u (2 * k + 1))
        ((1 / 4 : ℂ) * riemannZeta 3) := by
    refine (hsum_zeta.mul_left (1 / 4 : ℂ)).congr_fun fun k ↦ ?_
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hpow, hden]
    ring
  have htot := heven.even_add_odd (f := fun n : ℕ ↦ (1 - (-1 : ℂ) ^ n) * u n) hodd
  rw [zero_add] at htot
  have hsub := hsum_zeta.sub hsum_alt
  have hsub_eq : riemannZeta 3 - lerchZetaPaper (1 / 2) 3 1 = (1 / 4 : ℂ) * riemannZeta 3 := by
    refine hsub.unique (htot.congr_fun fun n ↦ ?_)
    ring
  linear_combination -hsub_eq

/-- Compiling counterexample to the literal $\lambda = -1$ parameter in Theorem 4
(`thm:alternatingcase`, `Hurwitz.tex`, lines 195 and 387): at $a = 0$, $x = 0$, and $s = 3$,
$\mathcal{Z}_-(3, 0, 0) = -\frac{7}{8}\zeta(3)$, whereas the literal expression with $L(-1, 3, 1)$
evaluates to $-\zeta(3)$. -/
theorem weightedHurwitzMinus_literal_lerch_neg_one_ne :
    weightedHurwitzMinus 3 0 0 ≠
      -(1 / 2 : ℂ) * Polynomial.aeval ((0 + 1 : ℝ) : ℂ) (Polynomial.euler 0) *
          hurwitzZetaReal 3 (0 + 1) -
        ∑ j ∈ Finset.range 1, ∑ l ∈ Finset.range (0 - j + 1),
          ((eulerNumber j : ℂ) / (2 : ℂ) ^ (0 - l + 1)) *
            ((0 : ℕ).choose j : ℂ) * ((0 - j).choose l : ℂ) *
              lerchZetaPaper (-1) (3 - l) (0 + 1) := by
  have hs3 : ((0 : ℕ) : ℝ) + 2 < (3 : ℂ).re := by norm_num
  have htrue := weightedHurwitzMinus_eq (s := 3) (a := 0) hs3 le_rfl
  simp only [zero_add, Complex.ofReal_one, hurwitzZetaReal_one, Finset.range_one,
    Finset.sum_singleton, tsub_zero, Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one,
    Polynomial.euler_zero, map_one, eulerNumber_zero, Rat.cast_one, pow_one, mul_one] at htrue ⊢
  rw [lerchZetaPaper_neg_one_eq_hurwitzZetaReal (by norm_num) zero_lt_one, hurwitzZetaReal_one,
    htrue, lerchZetaPaper_half_three_one]
  have hzeta_ne : riemannZeta 3 ≠ 0 := by
    intro h0
    have hpos := hurwitzZetaR_pos (s := 3) (by norm_num) zero_lt_one
    rw [hurwitzZetaR_def] at hpos
    simp only [Complex.ofReal_ofNat, hurwitzZetaReal_one, h0,
      Complex.zero_re, lt_self_iff_false] at hpos
  intro heq
  apply hzeta_ne
  linear_combination 8 * heq

/-- Compiling counterexample to the literal $\lambda = -1$ parameter in Lemma 7
(`lem:DirichletSeriesEuler`, `Hurwitz.tex`, lines 323 and 337): at $a = 0$, $x = 0$, and
$s = 3$, the alternating Dirichlet-Hurwitz series equals $L(1/2, 3, 1) = \frac{3}{4}\zeta(3)$,
whereas the literal right-hand side with $L(-1, 3, 1)$ evaluates to $\zeta(3)$. -/
theorem dirichlet_hurwitz_euler_literal_lerch_neg_one_ne :
    (∑' k : ℕ,
      (-1 : ℂ) ^ (k + 2) *
        Polynomial.aeval (((k + 1 : ℕ) : ℝ) + (0 : ℝ) + 1 : ℂ) (Polynomial.euler 0) /
          (((k + 1 : ℕ) : ℝ) + (0 : ℝ) : ℂ) ^ (3 : ℂ)) ≠
      ∑ j ∈ Finset.range 1, ∑ l ∈ Finset.range (0 - j + 1),
        ((eulerNumber j : ℂ) / (2 : ℂ) ^ (0 - l)) *
          ((0 : ℕ).choose j : ℂ) * ((0 - j).choose l : ℂ) *
            lerchZetaPaper (-1) (3 - l) ((0 : ℝ) + 1) := by
  have hs3 : ((0 : ℕ) : ℝ) + 2 < (3 : ℂ).re := by norm_num
  have htrue := dirichlet_hurwitz_euler (s := 3) (a := 0) hs3 le_rfl
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.cast_zero, sub_zero,
    Nat.choose_zero_right, Nat.cast_one, eulerNumber_zero, Rat.cast_one, pow_zero, div_one,
    one_mul] at htrue ⊢
  rw [htrue, lerchZetaPaper_half_three_one,
    lerchZetaPaper_neg_one_eq_hurwitzZetaReal (by norm_num) zero_lt_one, hurwitzZetaReal_one]
  have hzeta_ne : riemannZeta 3 ≠ 0 := by
    intro h0
    have hpos := hurwitzZetaR_pos (s := 3) (by norm_num) zero_lt_one
    rw [hurwitzZetaR_def] at hpos
    simp only [Complex.ofReal_ofNat, hurwitzZetaReal_one, h0,
      Complex.zero_re, lt_self_iff_false] at hpos
  intro heq
  apply hzeta_ne
  linear_combination -4 * heq

end AlternatingCounterexample

end Papers.arxiv_2302_01865
