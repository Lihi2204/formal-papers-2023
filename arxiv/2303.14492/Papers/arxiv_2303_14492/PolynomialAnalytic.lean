module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "Characterization of the
   Bernoulli polynomials via the Raabe functional equation", arXiv:2303.14492 (v1),
   https://arxiv.org/abs/2303.14492. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2303_14492.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Polynomial and Complex Analytic Solutions of the Raabe Functional Equation

This module characterizes the polynomial and complex entire/analytic solutions of the Raabe
functional equation $(\mathbb{E}_{n, a})$ for every $n \in \mathbb{N}_0$ and integer $a \ge 2$
following `arXiv:2303.14492v1`, proving that in both classes the solution space is spanned by the
$n$-th Bernoulli polynomial $B_n$. All proofs rely solely on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.bernoulliPolyC_derivative_succ`: derivative identity
  $B_{n + 1}'(X) = (n + 1) B_n(X)$ in $\mathbb{C}[X]$.
- `Papers.arxiv_2303_14492.poly_satisfiesRaabe_iff`: for $n \in \mathbb{N}_0$ and $a \ge 2$, the
  solutions of $(\mathbb{E}_{n, a})$ in $\mathbb{C}[X]$ are precisely $\lambda B_n(X)$
  ($\lambda \in \mathbb{C}$).
- `Papers.arxiv_2303_14492.RealPolySatisfiesRaabe`,
  `Papers.arxiv_2303_14492.real_poly_satisfiesRaabe_iff`: real polynomial counterpart in
  $\mathbb{R}[X]$ characterizing scalar multiples of `bernoulliPolyR n`.
- `Papers.arxiv_2303_14492.entire_satisfiesRaabe_zero_eq_const`: every complex analytic solution
  of $(\mathbb{E}_{0, a})$ ($a \ge 2$) on $\mathbb{C}$ is constant, proved via compactness of the
  closed ball of radius $2$, iteration of $(\mathbb{E}_{0, a})$, and Liouville's theorem.
- `Papers.arxiv_2303_14492.entire_satisfiesRaabe_iff`,
  `Papers.arxiv_2303_14492.analytic_satisfiesRaabe_iff`: for $n \in \mathbb{N}_0$ and $a \ge 2$,
  the complex analytic functions on $\mathbb{C}$ solving $(\mathbb{E}_{n, a})$ are precisely
  $z \mapsto \lambda B_n(z)$ ($\lambda \in \mathbb{C}$).

## Source correspondence

- Equation `\eqref{eq4}` (`main.tex:105`): `bernoulliPolyC_derivative_succ`,
  `bernoulliPolyC_derivative`.
- Theorem `\ref{t1}` (`main.tex:197-217`): `poly_satisfiesRaabe_iff`,
  `poly_eval_satisfiesRaabe_iff`, `real_poly_satisfiesRaabe_iff`,
  `real_poly_eval_satisfiesRaabe_iff`, `monic_poly_satisfiesRaabe_iff`.
- Theorem `\ref{t2}`, Step 1 (`main.tex:225-248`): `entire_satisfiesRaabe_zero_eq_const`.
- Theorem `\ref{t2}` (`main.tex:219-250`): `entire_satisfiesRaabe_iff`,
  `analytic_satisfiesRaabe_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2303_14492

/-! ### Bernoulli Polynomial Identities in $\mathbb{C}[X]$ and $\mathbb{R}[X]$ -/

/-- The zeroth complex Bernoulli polynomial is `1`. -/
@[simp]
theorem bernoulliPolyC_zero : bernoulliPolyC 0 = 1 := by
  rw [bernoulliPolyC_def, Polynomial.bernoulli_zero, Polynomial.map_one]

/-- The zeroth real Bernoulli polynomial is `1`. -/
@[simp]
theorem bernoulliPolyR_zero : bernoulliPolyR 0 = 1 := by
  rw [bernoulliPolyR_def, Polynomial.bernoulli_zero, Polynomial.map_one]

/-- The degree-`n` coefficient of `bernoulliPolyC n` is `1`. -/
@[simp]
theorem bernoulliPolyC_coeff_self (n : ℕ) : (bernoulliPolyC n).coeff n = 1 := by
  simp [bernoulliPolyC_def, Polynomial.coeff_bernoulli]

/-- Every complex Bernoulli polynomial `bernoulliPolyC n` is monic of degree `n`. -/
theorem bernoulliPolyC_natDegree (n : ℕ) : (bernoulliPolyC n).natDegree = n := by
  apply le_antisymm
  · rw [bernoulliPolyC_def]
    refine (Polynomial.natDegree_map_le).trans ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_bernoulli, ite_eq_right_iff.mpr]
    omega
  · exact Polynomial.le_natDegree_of_ne_zero (by simp)

/-- Every complex Bernoulli polynomial `bernoulliPolyC n` is monic. -/
theorem bernoulliPolyC_monic (n : ℕ) : (bernoulliPolyC n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, bernoulliPolyC_natDegree,
    bernoulliPolyC_coeff_self]

/-- Mapping `bernoulliPolyR n` along `algebraMap ℝ ℂ` yields `bernoulliPolyC n`. -/
@[simp]
theorem bernoulliPolyR_map_complex (n : ℕ) :
    (bernoulliPolyR n).map (algebraMap ℝ ℂ) = bernoulliPolyC n := by
  rw [bernoulliPolyR_def, bernoulliPolyC_def, Polynomial.map_map]
  congr 1

/-- Derivative formula $B_{n + 1}'(X) = (n + 1) B_n(X)$ for complex Bernoulli polynomials. -/
theorem bernoulliPolyC_derivative_succ (n : ℕ) :
    (bernoulliPolyC (n + 1)).derivative = Polynomial.C ((n + 1 : ℂ)) * bernoulliPolyC n := by
  rw [bernoulliPolyC_def, Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one,
    Polynomial.map_mul, ← bernoulliPolyC_def]
  congr 1
  simp

/-- Derivative formula $B_n'(X) = n B_{n - 1}(X)$ for complex Bernoulli polynomials. -/
theorem bernoulliPolyC_derivative (n : ℕ) :
    (bernoulliPolyC n).derivative = Polynomial.C (n : ℂ) * bernoulliPolyC (n - 1) := by
  rcases n with _ | n
  · simp
  · simpa [Nat.cast_add, Nat.cast_one] using bernoulliPolyC_derivative_succ n

/-! ### Characterization of Polynomial Solutions -/

private theorem polySatisfiesRaabe_C_mul {n a : ℕ} {P : ℂ[X]}
    (hP : PolySatisfiesRaabe n a P) (c : ℂ) :
    PolySatisfiesRaabe n a (Polynomial.C c * P) := by
  rw [polySatisfiesRaabe_iff_eval] at hP ⊢
  have hP_mem : (fun z : ℂ ↦ P.eval z) ∈ raabeSubmodule ℂ n a :=
    (mem_raabeSubmodule_iff n a _).mpr hP
  have hmem : SatisfiesRaabe ℂ n a (c • fun z : ℂ ↦ P.eval z) :=
    (mem_raabeSubmodule_iff n a _).mp ((raabeSubmodule ℂ n a).smul_mem c hP_mem)
  have hfun : (fun z : ℂ ↦ (Polynomial.C c * P).eval z) = (c • fun z : ℂ ↦ P.eval z) := by
    ext z
    simp [Polynomial.eval_mul, Polynomial.eval_C, Pi.smul_apply, smul_eq_mul]
  rwa [hfun]

private theorem polySatisfiesRaabe_derivative {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) {P : ℂ[X]}
    (hP : PolySatisfiesRaabe n a P) :
    PolySatisfiesRaabe (n - 1) a P.derivative := by
  rw [polySatisfiesRaabe_iff_eval] at hP ⊢
  have hderiv := SatisfiesRaabe.deriv hn ha P.differentiable hP
  have heq : (fun w : ℂ ↦ P.derivative.eval w) =
      (_root_.deriv fun u : ℂ ↦ P.eval u) := by
    ext w
    exact P.deriv.symm
  rwa [heq]

private theorem coeff_comp_C_mul_X_self {a : ℂ} (ha : a ≠ 0) (P : ℂ[X]) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff P.natDegree =
      P.leadingCoeff * a ^ P.natDegree := by
  have hq_deg : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.C_mul_X_eq_monomial, Polynomial.natDegree_monomial_eq 1 ha]
  have hq_lead : (Polynomial.C a * Polynomial.X).leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, hq_deg, Polynomial.coeff_C_mul_X]
    simp
  have h := Polynomial.coeff_comp_degree_mul_degree (p := P)
    (q := Polynomial.C a * Polynomial.X) (by rw [hq_deg]; exact one_ne_zero)
  simpa only [hq_deg, hq_lead, mul_one] using h

private theorem coeff_comp_X_add_C_self (b : ℂ) (P : ℂ[X]) :
    (P.comp (Polynomial.X + Polynomial.C b)).coeff P.natDegree = P.leadingCoeff := by
  have hq_deg : (Polynomial.X + Polynomial.C b).natDegree = 1 :=
    Polynomial.natDegree_X_add_C b
  have hq_lead : (Polynomial.X + Polynomial.C b).leadingCoeff = 1 :=
    Polynomial.monic_X_add_C b
  have h := Polynomial.coeff_comp_degree_mul_degree (p := P)
    (q := Polynomial.X + Polynomial.C b) (by rw [hq_deg]; exact one_ne_zero)
  simpa only [hq_deg, hq_lead, mul_one, one_pow] using h

/-- For every $n \in \mathbb{N}_0$ and integer $a \ge 2$, the solutions of the Raabe functional
equation $(\mathbb{E}_{n, a})$ in $\mathbb{C}[X]$ are precisely the scalar multiples
$\lambda B_n(X)$ ($\lambda \in \mathbb{C}$). -/
theorem poly_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a) (P : ℂ[X]) :
    PolySatisfiesRaabe n a P ↔ ∃ c : ℂ, P = Polynomial.C c * bernoulliPolyC n := by
  constructor
  · revert P
    induction n with
    | zero =>
      intro P hP
      by_cases hP0 : P = 0
      · exact ⟨0, by simp [hP0]⟩
      · set d : ℕ := P.natDegree
        set c : ℂ := P.leadingCoeff
        have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        have ha0 : a ≠ 0 := by omega
        have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
        have hdef := (polySatisfiesRaabe_def 0 a P).mp hP
        have hcoeff := congrArg (fun Q : ℂ[X] ↦ Q.coeff d) hdef
        have hlhs : (P.comp (Polynomial.C (a : ℂ) * Polynomial.X)).coeff d =
            c * (a : ℂ) ^ d :=
          coeff_comp_C_mul_X_self haC P
        have hrhs :
            (Polynomial.C ((a : ℂ) ^ (((0 : ℕ) : ℤ) - 1)) *
              ∑ k ∈ Finset.range a,
                P.comp (Polynomial.X + Polynomial.C ((k : ℂ) / (a : ℂ)))).coeff d = c := by
          rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          have hterm : ∀ k ∈ Finset.range a,
              (P.comp (Polynomial.X + Polynomial.C ((k : ℂ) / (a : ℂ)))).coeff d = c := by
            intro k _
            exact coeff_comp_X_add_C_self ((k : ℂ) / (a : ℂ)) P
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hzpow : (a : ℂ) ^ (((0 : ℕ) : ℤ) - 1) = (a : ℂ)⁻¹ := by simp
          rw [hzpow, inv_mul_cancel_left₀ haC]
        rw [hlhs, hrhs] at hcoeff
        have hapowC : (a : ℂ) ^ d = 1 :=
          mul_left_cancel₀ hc (by simpa using hcoeff)
        have hapow : a ^ d = 1 := by
          exact_mod_cast hapowC
        have hd0 : d = 0 := by
          by_contra hd_ne
          have hgt : 1 < a ^ d := one_lt_pow₀ (by omega : 1 < a) hd_ne
          omega
        refine ⟨c, ?_⟩
        have hPC : P = Polynomial.C (P.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : P.coeff 0 = c := by
          rw [← hd0]
          rfl
        rw [hPC, hc0, bernoulliPolyC_zero, mul_one]
    | succ n ih =>
      intro P hP
      have hderiv : PolySatisfiesRaabe n a P.derivative := by
        simpa using polySatisfiesRaabe_derivative (by omega : 1 ≤ n + 1) (by omega : 1 ≤ a) hP
      obtain ⟨lam, hlam⟩ := ih P.derivative hderiv
      have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      set μ : ℂ := lam / (n + 1 : ℂ)
      set Q : ℂ[X] := P - Polynomial.C μ * bernoulliPolyC (n + 1)
      have hQ_deriv : Q.derivative = 0 := by
        simp only [Q, map_sub, Polynomial.derivative_C_mul, bernoulliPolyC_derivative_succ, hlam]
        rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ lam hn1, sub_self]
      set c₀ : ℂ := Q.coeff 0
      have hQ_eq : Q = Polynomial.C c₀ := Polynomial.eq_C_of_derivative_eq_zero hQ_deriv
      have hP_mem : (fun z : ℂ ↦ P.eval z) ∈ raabeSubmodule ℂ (n + 1) a :=
        (mem_raabeSubmodule_iff (n + 1) a _).mpr
          ((polySatisfiesRaabe_iff_eval (n + 1) a P).mp hP)
      have hB_mem :
          (fun z : ℂ ↦ (bernoulliPolyC (n + 1)).eval z) ∈ raabeSubmodule ℂ (n + 1) a :=
        (mem_raabeSubmodule_iff (n + 1) a _).mpr
          (bernoulliPolyC_eval_satisfiesRaabe (n + 1) (by omega : 1 ≤ a))
      have hQ_mem :
          ((fun z : ℂ ↦ P.eval z) - μ • fun z : ℂ ↦ (bernoulliPolyC (n + 1)).eval z) ∈
            raabeSubmodule ℂ (n + 1) a :=
        (raabeSubmodule ℂ (n + 1) a).sub_mem hP_mem
          ((raabeSubmodule ℂ (n + 1) a).smul_mem μ hB_mem)
      have hQ_eval : ∀ z : ℂ,
          ((fun w : ℂ ↦ P.eval w) - μ • fun w : ℂ ↦ (bernoulliPolyC (n + 1)).eval w) z = c₀ := by
        intro z
        have hz := congrArg (fun R : ℂ[X] ↦ R.eval z) hQ_eq
        simpa [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hz
      have hconst_raabe : SatisfiesRaabe ℂ (n + 1) a (fun _ : ℂ ↦ c₀) := by
        have hfun : (fun _ : ℂ ↦ c₀) =
            ((fun w : ℂ ↦ P.eval w) - μ • fun w : ℂ ↦ (bernoulliPolyC (n + 1)).eval w) := by
          ext z
          exact (hQ_eval z).symm
        rw [hfun]
        exact (mem_raabeSubmodule_iff (n + 1) a _).mp hQ_mem
      have hz0 := satisfiesRaabe_apply hconst_raabe 0
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hz0
      have hpow : (a : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * ((a : ℂ) * c₀) =
          (a : ℂ) ^ (n + 1) * c₀ := by
        have hexp : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
        rw [hexp, zpow_natCast, ← mul_assoc, ← pow_succ]
      rw [hpow] at hz0
      have hsub : ((a : ℂ) ^ (n + 1) - 1) * c₀ = 0 := by
        linear_combination -hz0
      have hapow_ne : (a : ℂ) ^ (n + 1) - 1 ≠ 0 := by
        intro h_eq
        have hapow1 : (a : ℂ) ^ (n + 1) = 1 := sub_eq_zero.mp h_eq
        have hnat : a ^ (n + 1) = 1 := by exact_mod_cast hapow1
        have hgt : 1 < a ^ (n + 1) := one_lt_pow₀ (by omega : 1 < a) (by omega)
        omega
      have hc₀ : c₀ = 0 := (mul_eq_zero.mp hsub).resolve_left hapow_ne
      refine ⟨μ, ?_⟩
      have hQ0 : Q = 0 := by simp [hQ_eq, hc₀]
      exact sub_eq_zero.mp hQ0
  · rintro ⟨c, rfl⟩
    exact polySatisfiesRaabe_C_mul (bernoulliPolyC_satisfiesRaabe n (by omega)) c

/-- Pointwise complex polynomial formulation of the Raabe characterization. -/
theorem poly_eval_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a) (P : ℂ[X]) :
    SatisfiesRaabe ℂ n a (fun z ↦ P.eval z) ↔ ∃ c : ℂ, P = Polynomial.C c * bernoulliPolyC n := by
  rw [← polySatisfiesRaabe_iff_eval, poly_satisfiesRaabe_iff n ha P]

/-- For every $n \in \mathbb{N}_0$ and integer $a \ge 2$, `bernoulliPolyC n` is the unique monic
polynomial in $\mathbb{C}[X]$ solving $(\mathbb{E}_{n, a})$. -/
theorem monic_poly_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a) {P : ℂ[X]} (hP : P.Monic) :
    PolySatisfiesRaabe n a P ↔ P = bernoulliPolyC n := by
  rw [poly_satisfiesRaabe_iff n ha P]
  constructor
  · rintro ⟨c, rfl⟩
    have hlead : (Polynomial.C c * bernoulliPolyC n).leadingCoeff = c := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (bernoulliPolyC_monic n).leadingCoeff, mul_one]
    have hc1 : c = 1 := by
      rw [← hlead]
      exact hP.leadingCoeff
    simp [hc1]
  · rintro rfl
    exact ⟨1, by simp⟩

/-- Polynomial version of the Raabe functional equation $(\mathbb{E}_{n, a})$ in $\mathbb{R}[X]$.
-/
def RealPolySatisfiesRaabe (n a : ℕ) (P : ℝ[X]) : Prop :=
  P.comp (Polynomial.C (a : ℝ) * Polynomial.X) =
    Polynomial.C ((a : ℝ) ^ ((n : ℤ) - 1)) *
      ∑ k ∈ Finset.range a, P.comp (Polynomial.X + Polynomial.C ((k : ℝ) / (a : ℝ)))

/-- Explicit polynomial identity defining `RealPolySatisfiesRaabe`. -/
theorem realPolySatisfiesRaabe_def (n a : ℕ) (P : ℝ[X]) :
    RealPolySatisfiesRaabe n a P ↔
      P.comp (Polynomial.C (a : ℝ) * Polynomial.X) =
        Polynomial.C ((a : ℝ) ^ ((n : ℤ) - 1)) *
          ∑ k ∈ Finset.range a, P.comp (Polynomial.X + Polynomial.C ((k : ℝ) / (a : ℝ))) :=
  Iff.rfl

/-- Polynomial equality in $(\mathbb{E}_{n, a})$ over $\mathbb{R}$ is equivalent to pointwise
equality on $\mathbb{R}$. -/
theorem realPolySatisfiesRaabe_iff_eval (n a : ℕ) (P : ℝ[X]) :
    RealPolySatisfiesRaabe n a P ↔ SatisfiesRaabe ℝ n a (fun x ↦ P.eval x) := by
  rw [realPolySatisfiesRaabe_def, satisfiesRaabe_def]
  constructor
  · intro h x
    have hx := congrArg (fun Q : ℝ[X] ↦ Q.eval x) h
    simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using hx
  · intro h
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using h x

/-- A real polynomial satisfies $(\mathbb{E}_{n, a})$ if and only if its complexification does. -/
theorem realPolySatisfiesRaabe_iff_map (n a : ℕ) (P : ℝ[X]) :
    RealPolySatisfiesRaabe n a P ↔ PolySatisfiesRaabe n a (P.map (algebraMap ℝ ℂ)) := by
  rw [realPolySatisfiesRaabe_def, polySatisfiesRaabe_def]
  have hinj : Function.Injective (Polynomial.map (algebraMap ℝ ℂ)) :=
    Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [← hinj.eq_iff]
  simp only [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_add, Polynomial.map_natCast, map_zpow₀, map_div₀,
    map_natCast]

/-- For every $n \in \mathbb{N}_0$ and integer $a \ge 2$, the solutions of $(\mathbb{E}_{n, a})$ in
$\mathbb{R}[X]$ are precisely the scalar multiples $c B_n(X)$ ($c \in \mathbb{R}$). -/
theorem real_poly_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a) (P : ℝ[X]) :
    RealPolySatisfiesRaabe n a P ↔ ∃ c : ℝ, P = Polynomial.C c * bernoulliPolyR n := by
  rw [realPolySatisfiesRaabe_iff_map, poly_satisfiesRaabe_iff n ha]
  constructor
  · rintro ⟨c, hc⟩
    have hcoeff := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) hc
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, bernoulliPolyC_coeff_self,
      mul_one] at hcoeff
    refine ⟨P.coeff n, ?_⟩
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [hc, ← hcoeff, Polynomial.map_mul, Polynomial.map_C, bernoulliPolyR_map_complex]
  · rintro ⟨c, rfl⟩
    refine ⟨algebraMap ℝ ℂ c, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, bernoulliPolyR_map_complex]

/-- Pointwise real polynomial formulation of the Raabe characterization. -/
theorem real_poly_eval_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a) (P : ℝ[X]) :
    SatisfiesRaabe ℝ n a (fun x ↦ P.eval x) ↔ ∃ c : ℝ, P = Polynomial.C c * bernoulliPolyR n := by
  rw [← realPolySatisfiesRaabe_iff_eval, real_poly_satisfiesRaabe_iff n ha P]

/-! ### Characterization of Complex Analytic Solutions -/

/-- Every complex analytic function $f : \mathbb{C} \to \mathbb{C}$ solving $(\mathbb{E}_{0, a})$
for an integer $a \ge 2$ is constant. -/
theorem entire_satisfiesRaabe_zero_eq_const {a : ℕ} (ha : 2 ≤ a)
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf : SatisfiesRaabe ℂ 0 a f) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c := by
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) 2) hf_diff.continuous.continuousOn
  have hbound : ∀ z : ℂ, ‖f z‖ ≤ M := by
    intro z
    have ha_gt : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖z‖ ha_gt
    set k : ℕ := m + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
    have hz_le : ‖z‖ ≤ (a : ℝ) ^ k := by
      have hm_le : (a : ℝ) ^ m ≤ (a : ℝ) ^ k :=
        pow_le_pow_right₀ ha_gt.le (Nat.le_succ m)
      exact hm.le.trans hm_le
    set N : ℕ := a ^ k
    have hN_pos : 0 < N := pow_pos (by omega : 0 < a) k
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hNR_eq : (N : ℝ) = (a : ℝ) ^ k := by simp [N]
    set z₀ : ℂ := z / (N : ℂ)
    have hz₀_norm : ‖z₀‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, div_le_one hNR_pos, hNR_eq]
      exact hz_le
    have hfN : SatisfiesRaabe ℂ 0 N f := hf.pow (by omega : 1 ≤ a) hk
    have hfz : f z = (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N, f (z₀ + (l : ℂ) / (N : ℂ)) := by
      have hz₀_mul : (N : ℂ) * z₀ = z := mul_div_cancel₀ z hNC_ne
      have happ := satisfiesRaabe_apply hfN z₀
      have hzpow : (N : ℂ) ^ (((0 : ℕ) : ℤ) - 1) = (N : ℂ)⁻¹ := by simp
      rwa [hz₀_mul, hzpow] at happ
    have hterm_le : ∀ l ∈ Finset.range N, ‖f (z₀ + (l : ℂ) / (N : ℂ))‖ ≤ M := by
      intro l hl
      rw [Finset.mem_range] at hl
      apply hM
      rw [Metric.mem_closedBall, dist_zero_right]
      have hl_norm : ‖(l : ℂ) / (N : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hNR_pos]
        exact_mod_cast hl.le
      calc ‖z₀ + (l : ℂ) / (N : ℂ)‖
          ≤ ‖z₀‖ + ‖(l : ℂ) / (N : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add hz₀_norm hl_norm
        _ = 2 := by norm_num
    rw [hfz, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ l ∈ Finset.range N, f (z₀ + (l : ℂ) / (N : ℂ))‖
        ≤ (N : ℝ)⁻¹ * ∑ l ∈ Finset.range N, ‖f (z₀ + (l : ℂ) / (N : ℂ))‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _l ∈ Finset.range N, M := by
          gcongr with l hl
          exact hterm_le l hl
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * M) := by
          simp
      _ = M := inv_mul_cancel_left₀ hNR_pos.ne' M
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hbound z
  refine ⟨f 0, fun z ↦ ?_⟩
  exact hf_diff.apply_eq_apply_of_bounded hbdd z 0

private def polyAntideriv (Q : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff i / (i + 1 : ℂ)) * Polynomial.X ^ (i + 1)

private theorem polyAntideriv_derivative (Q : ℂ[X]) :
    (polyAntideriv Q).derivative = Q := by
  rw [polyAntideriv, map_sum]
  have hterm : ∀ i ∈ Finset.range (Q.natDegree + 1),
      (Polynomial.C (Q.coeff i / (i + 1 : ℂ)) * Polynomial.X ^ (i + 1)).derivative =
        Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    intro i _
    have hi : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hcast : ((i + 1 : ℕ) : ℂ) = (i : ℂ) + 1 := by push_cast; rfl
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      ← mul_assoc, ← Polynomial.C_mul, ← hcast, div_mul_cancel₀ (Q.coeff i) hi]
  rw [Finset.sum_congr rfl hterm, ← Polynomial.as_sum_range_C_mul_X_pow]

private theorem exists_poly_of_iteratedDeriv_eq_const :
    ∀ (n : ℕ) {f : ℂ → ℂ}, Differentiable ℂ f →
      (∃ c₀ : ℂ, ∀ z : ℂ, _root_.iteratedDeriv n f z = c₀) →
      ∃ P : ℂ[X], ∀ z : ℂ, f z = P.eval z
  | 0, f, _, ⟨c₀, hc₀⟩ =>
    ⟨Polynomial.C c₀, fun z ↦ by simpa using hc₀ z⟩
  | n + 1, f, hf_diff, ⟨c₀, hc₀⟩ => by
    have hderiv_diff : Differentiable ℂ (_root_.deriv f) := by
      rw [← iteratedDeriv_one]
      exact hf_diff.contDiff.differentiable_iteratedDeriv' 1
    have hderiv_iter : ∀ z : ℂ, _root_.iteratedDeriv n (_root_.deriv f) z = c₀ := by
      intro z
      rw [← iteratedDeriv_succ']
      exact hc₀ z
    obtain ⟨Q, hQ⟩ := exists_poly_of_iteratedDeriv_eq_const n hderiv_diff ⟨c₀, hderiv_iter⟩
    set R : ℂ[X] := polyAntideriv Q
    set g : ℂ → ℂ := fun z ↦ f z - R.eval z
    have hg_diff : Differentiable ℂ g := hf_diff.sub R.differentiable
    have hg_deriv : ∀ z : ℂ, _root_.deriv g z = 0 := by
      intro z
      have hdg : HasDerivAt g (_root_.deriv f z - R.derivative.eval z) z :=
        (hf_diff z).hasDerivAt.sub (R.hasDerivAt z)
      rw [hdg.deriv, hQ z, polyAntideriv_derivative Q, sub_self]
    refine ⟨R + Polynomial.C (g 0), fun z ↦ ?_⟩
    have hconst : g z = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv z 0
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    linear_combination hconst

/-- For every $n \in \mathbb{N}_0$ and integer $a \ge 2$, the complex analytic functions
$f : \mathbb{C} \to \mathbb{C}$ solving $(\mathbb{E}_{n, a})$ are precisely
$z \mapsto \lambda B_n(z)$ ($\lambda \in \mathbb{C}$). -/
theorem entire_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a)
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) :
    SatisfiesRaabe ℂ n a f ↔ ∃ c : ℂ, ∀ z : ℂ, f z = c * (bernoulliPolyC n).eval z := by
  constructor
  · intro hf
    have hiter_diff : ∀ m : ℕ, Differentiable ℂ (_root_.iteratedDeriv m f) :=
      fun m ↦ hf_diff.contDiff.differentiable_iteratedDeriv' m
    have hiter_raabe : SatisfiesRaabe ℂ 0 a (_root_.iteratedDeriv n f) := by
      simpa using hf.iteratedDeriv (by omega : 1 ≤ a) le_rfl (fun j _ ↦ hiter_diff j)
    obtain ⟨c₀, hc₀⟩ := entire_satisfiesRaabe_zero_eq_const ha (hiter_diff n) hiter_raabe
    obtain ⟨P, hP_eval⟩ := exists_poly_of_iteratedDeriv_eq_const n hf_diff ⟨c₀, hc₀⟩
    have hP_raabe : PolySatisfiesRaabe n a P := by
      rw [polySatisfiesRaabe_iff_eval]
      have hfun : (fun z : ℂ ↦ P.eval z) = f := by
        ext z
        exact (hP_eval z).symm
      rwa [hfun]
    obtain ⟨c, rfl⟩ := (poly_satisfiesRaabe_iff n ha P).mp hP_raabe
    refine ⟨c, fun z ↦ ?_⟩
    simpa [Polynomial.eval_mul, Polynomial.eval_C] using hP_eval z
  · rintro ⟨c, hc⟩
    have hB_mem : (fun z : ℂ ↦ (bernoulliPolyC n).eval z) ∈ raabeSubmodule ℂ n a :=
      (mem_raabeSubmodule_iff n a _).mpr
        (bernoulliPolyC_eval_satisfiesRaabe n (by omega : 1 ≤ a))
    have hmem : SatisfiesRaabe ℂ n a (c • fun z : ℂ ↦ (bernoulliPolyC n).eval z) :=
      (mem_raabeSubmodule_iff n a _).mp ((raabeSubmodule ℂ n a).smul_mem c hB_mem)
    have hfun : f = (c • fun z : ℂ ↦ (bernoulliPolyC n).eval z) := by
      ext z
      simpa [Pi.smul_apply, smul_eq_mul] using hc z
    rwa [hfun]

/-- Complex-analytic formulation of the entire Raabe characterization: for every
$n \in \mathbb{N}_0$ and integer $a \ge 2$, the functions $f : \mathbb{C} \to \mathbb{C}$ analytic
on $\mathbb{C}$ (`AnalyticOnNhd ℂ f Set.univ`) solving $(\mathbb{E}_{n, a})$ are precisely
$z \mapsto \lambda B_n(z)$ ($\lambda \in \mathbb{C}$). -/
theorem analytic_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a)
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f Set.univ) :
    SatisfiesRaabe ℂ n a f ↔ ∃ c : ℂ, ∀ z : ℂ, f z = c * (bernoulliPolyC n).eval z :=
  entire_satisfiesRaabe_iff n ha (fun z ↦ (hf_an z (Set.mem_univ z)).differentiableAt)

end Papers.arxiv_2303_14492
