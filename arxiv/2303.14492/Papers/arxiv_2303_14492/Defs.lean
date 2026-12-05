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

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Nat.PrimeFin

/-!
# Foundations for the Raabe Functional Equation

This module defines the Raabe functional equation $(\mathbb{E}_{n, a})$ following
`arXiv:2303.14492v1`, records the exponential generating function, Raabe's multiplication formula,
and Carlitz's symmetric generalization for the Bernoulli polynomials, and proves the structural
lemmas of Section 2 (vector-space structure, closure under differentiation, multiplicativity in
the step parameter $a$, and the prime-criterion remark) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.SatisfiesRaabe`: predicate expressing that $f : \mathbb{k} \to
  \mathbb{k}$ solves $(\mathbb{E}_{n, a})$.
- `Papers.arxiv_2303_14492.SatisfiesRaabeOn`: restricted version on a subset $S \subseteq
  \mathbb{R}$ (for functions with isolated singularities such as $\log(2\lvert\sin(\pi x)\rvert)$).
- `Papers.arxiv_2303_14492.PolySatisfiesRaabe`: polynomial form of $(\mathbb{E}_{n, a})$ in
  $\mathbb{C}[X]$, shown equivalent to pointwise evaluation in `polySatisfiesRaabe_iff_eval`.
- `Papers.arxiv_2303_14492.bernoulliPolyC_generating_function`: exponential generating function
  identity for complex Bernoulli polynomials.
- `Papers.arxiv_2303_14492.bernoulliFun_satisfiesRaabe`: Raabe's multiplication theorem for
  $B_n$ on $\mathbb{R}$.
- `Papers.arxiv_2303_14492.carlitz_bernoulli_symm`: Carlitz's symmetric identity for $B_n$.
- `Papers.arxiv_2303_14492.raabeSubmodule`: solution space as a $\mathbb{k}$-submodule.
- `Papers.arxiv_2303_14492.SatisfiesRaabe.deriv`: derivative of a solution of
  $(\mathbb{E}_{n, a})$ solves $(\mathbb{E}_{n - 1, a})$.
- `Papers.arxiv_2303_14492.SatisfiesRaabe.mul`: joint solutions of $(\mathbb{E}_{n, a})$ and
  $(\mathbb{E}_{n, b})$ solve $(\mathbb{E}_{n, a b})$.
- `Papers.arxiv_2303_14492.satisfiesRaabe_forall_iff_prime`: equivalence between solving
  $(\mathbb{E}_{n, a})$ for all $a \ge 1$ and solving $(\mathbb{E}_{n, p})$ for all primes $p$.

## Source correspondence

- Equation (1.1) (`main.tex:101`): `bernoulliPolyC_generating_function`.
- Equation (1.6) (`main.tex:124`): `carlitz_bernoulli_symm`.
- Equation $(\mathbb{E}_{n, a})$ (`main.tex:120`): `SatisfiesRaabe`, `PolySatisfiesRaabe`,
  `bernoulliFun_satisfiesRaabe`, `bernoulliPolyC_satisfiesRaabe`.
- Lemma 2.1 (`main.tex:134`): `raabeSubmodule`, `raabeSubmodule_real`,
  `raabeSubmodule_complex`.
- Lemma 2.2 (`main.tex:140`): `SatisfiesRaabe.deriv`, `SatisfiesRaabe.iteratedDeriv`.
- Lemma 2.3 (`main.tex:156`): `SatisfiesRaabe.mul`, `SatisfiesRaabe.pow`.
- Remark 2.4 (`main.tex:189`): `satisfiesRaabe_of_prime`, `satisfiesRaabe_forall_iff_prime`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2303_14492

/-- A function `f : 𝕜 → 𝕜` satisfies the Raabe functional equation $(\mathbb{E}_{n, a})$ if
$f(a x) = a^{n - 1} \sum_{k = 0}^{a - 1} f(x + k / a)$ for all $x \in \mathbb{k}$. -/
def SatisfiesRaabe (𝕜 : Type*) [Field 𝕜] (n a : ℕ) (f : 𝕜 → 𝕜) : Prop :=
  ∀ x : 𝕜, f ((a : 𝕜) * x) =
    (a : 𝕜) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range a, f (x + (k : 𝕜) / (a : 𝕜))

theorem satisfiesRaabe_def (𝕜 : Type*) [Field 𝕜] (n a : ℕ) (f : 𝕜 → 𝕜) :
    SatisfiesRaabe 𝕜 n a f ↔ ∀ x : 𝕜, f ((a : 𝕜) * x) =
      (a : 𝕜) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range a, f (x + (k : 𝕜) / (a : 𝕜)) :=
  Iff.rfl

theorem satisfiesRaabe_apply {𝕜 : Type*} [Field 𝕜] {n a : ℕ} {f : 𝕜 → 𝕜}
    (hf : SatisfiesRaabe 𝕜 n a f) (x : 𝕜) :
    f ((a : 𝕜) * x) =
      (a : 𝕜) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range a, f (x + (k : 𝕜) / (a : 𝕜)) :=
  hf x

/-- Restricted Raabe functional equation $(\mathbb{E}_{n, a})$ on a subset $S \subseteq
\mathbb{R}$ (required when $f$ has singularities on a discrete set such as $\mathbb{Z}$). -/
def SatisfiesRaabeOn (S : Set ℝ) (n a : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, f ((a : ℝ) * x) =
    (a : ℝ) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range a, f (x + (k : ℝ) / (a : ℝ))

theorem satisfiesRaabeOn_def (S : Set ℝ) (n a : ℕ) (f : ℝ → ℝ) :
    SatisfiesRaabeOn S n a f ↔ ∀ x ∈ S, f ((a : ℝ) * x) =
      (a : ℝ) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range a, f (x + (k : ℝ) / (a : ℝ)) :=
  Iff.rfl

theorem satisfiesRaabeOn_apply {S : Set ℝ} {n a : ℕ} {f : ℝ → ℝ}
    (hf : SatisfiesRaabeOn S n a f) {x : ℝ} (hx : x ∈ S) :
    f ((a : ℝ) * x) =
      (a : ℝ) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range a, f (x + (k : ℝ) / (a : ℝ)) :=
  hf x hx

/-- Every global solution of $(\mathbb{E}_{n, a})$ on $\mathbb{R}$ restricts to a solution on any
subset $S \subseteq \mathbb{R}$. -/
theorem SatisfiesRaabe.toOn {n a : ℕ} {f : ℝ → ℝ} (hf : SatisfiesRaabe ℝ n a f) (S : Set ℝ) :
    SatisfiesRaabeOn S n a f :=
  fun x _ ↦ hf x

/-- The $n$-th Bernoulli polynomial with complex coefficients. -/
def bernoulliPolyC (n : ℕ) : ℂ[X] :=
  Polynomial.map (algebraMap ℚ ℂ) (Polynomial.bernoulli n)

theorem bernoulliPolyC_def (n : ℕ) :
    bernoulliPolyC n = Polynomial.map (algebraMap ℚ ℂ) (Polynomial.bernoulli n) := by
  rfl

/-- Evaluating `bernoulliPolyC n` at $z \in \mathbb{C}$ agrees with `Polynomial.aeval z` of the
rational Bernoulli polynomial. -/
theorem bernoulliPolyC_eval_eq_aeval (n : ℕ) (z : ℂ) :
    (bernoulliPolyC n).eval z = Polynomial.aeval z (Polynomial.bernoulli n) := by
  rw [bernoulliPolyC_def, Polynomial.eval_map_algebraMap]

@[simp]
theorem bernoulliPolyC_eval_ofReal (n : ℕ) (x : ℝ) :
    (bernoulliPolyC n).eval (x : ℂ) = (bernoulliFun n x : ℂ) := by
  rw [bernoulliPolyC_eval_eq_aeval, bernoulliFun, Polynomial.eval_map_algebraMap]
  have hring : (algebraMap ℚ ℂ) = (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) := by
    ext q; simp
  change Polynomial.eval₂ (algebraMap ℚ ℂ) (algebraMap ℝ ℂ x) (Polynomial.bernoulli n) =
    algebraMap ℝ ℂ (Polynomial.aeval x (Polynomial.bernoulli n))
  rw [Polynomial.aeval_def, hring,
    ← Polynomial.hom_eval₂ (Polynomial.bernoulli n) (algebraMap ℚ ℝ) (algebraMap ℝ ℂ) x]

/-- Exponential generating function identity
$(\sum_{n = 0}^\infty \frac{B_n(z)}{n!} T^n) (e^T - 1) = T e^{z T}$ in `PowerSeries ℂ` for every
$z \in \mathbb{C}$. -/
theorem bernoulliPolyC_generating_function (z : ℂ) :
    (PowerSeries.mk fun n : ℕ ↦ (bernoulliPolyC n).eval z / (n.factorial : ℂ)) *
        (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale z (PowerSeries.exp ℂ) := by
  have hgen := Polynomial.bernoulli_generating_function z
  have hmk :
      (PowerSeries.mk fun n : ℕ ↦ (bernoulliPolyC n).eval z / (n.factorial : ℂ)) =
        PowerSeries.mk fun n : ℕ ↦
          Polynomial.aeval z ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := by
    ext n
    simp [bernoulliPolyC_eval_eq_aeval, div_eq_inv_mul, Rat.smul_def]
  rwa [hmk]

/-- The $n$-th Bernoulli polynomial with real coefficients. -/
def bernoulliPolyR (n : ℕ) : ℝ[X] :=
  Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli n)

theorem bernoulliPolyR_def (n : ℕ) :
    bernoulliPolyR n = Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli n) := by
  rfl

@[simp]
theorem bernoulliPolyR_eval (n : ℕ) (x : ℝ) :
    (bernoulliPolyR n).eval x = bernoulliFun n x := by
  rw [bernoulliPolyR_def, bernoulliFun]

/-- Polynomial version of the Raabe functional equation $(\mathbb{E}_{n, a})$ in $\mathbb{C}[X]$.
-/
def PolySatisfiesRaabe (n a : ℕ) (P : ℂ[X]) : Prop :=
  P.comp (Polynomial.C (a : ℂ) * Polynomial.X) =
    Polynomial.C ((a : ℂ) ^ ((n : ℤ) - 1)) *
      ∑ k ∈ Finset.range a, P.comp (Polynomial.X + Polynomial.C ((k : ℂ) / (a : ℂ)))

theorem polySatisfiesRaabe_def (n a : ℕ) (P : ℂ[X]) :
    PolySatisfiesRaabe n a P ↔
      P.comp (Polynomial.C (a : ℂ) * Polynomial.X) =
        Polynomial.C ((a : ℂ) ^ ((n : ℤ) - 1)) *
          ∑ k ∈ Finset.range a, P.comp (Polynomial.X + Polynomial.C ((k : ℂ) / (a : ℂ))) :=
  Iff.rfl

/-- Polynomial equality in $(\mathbb{E}_{n, a})$ is equivalent to pointwise equality on
$\mathbb{C}$. -/
theorem polySatisfiesRaabe_iff_eval (n a : ℕ) (P : ℂ[X]) :
    PolySatisfiesRaabe n a P ↔ SatisfiesRaabe ℂ n a (fun z ↦ P.eval z) := by
  constructor
  · intro h z
    have hz := congrArg (fun Q : ℂ[X] ↦ Q.eval z) h
    simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using hz
  · intro h
    apply Polynomial.funext
    intro z
    simpa [Polynomial.eval_comp, Polynomial.eval_finsetSum] using h z

/-- Raabe's multiplication theorem: for every $n \in \mathbb{N}_0$ and integer $a \ge 1$, the real
Bernoulli function $B_n$ solves $(\mathbb{E}_{n, a})$. -/
theorem bernoulliFun_satisfiesRaabe (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    SatisfiesRaabe ℝ n a (bernoulliFun n) := by
  intro x
  have ha0 : a ≠ 0 := by omega
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  have hmul := bernoulliFun_mul n ha0 x
  have hpow : (a : ℝ) ^ n / (a : ℝ) = (a : ℝ) ^ ((n : ℤ) - 1) := by
    rw [zpow_sub₀ haR, zpow_natCast, zpow_one]
  rwa [hpow] at hmul

/-- Raabe's multiplication theorem in $\mathbb{C}[X]$: `bernoulliPolyC n` satisfies
$(\mathbb{E}_{n, a})$ for every integer $a \ge 1$. -/
theorem bernoulliPolyC_satisfiesRaabe (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    PolySatisfiesRaabe n a (bernoulliPolyC n) := by
  set lhs : ℂ[X] := (bernoulliPolyC n).comp (Polynomial.C (a : ℂ) * Polynomial.X)
  set rhs : ℂ[X] := Polynomial.C ((a : ℂ) ^ ((n : ℤ) - 1)) *
    ∑ k ∈ Finset.range a,
      (bernoulliPolyC n).comp (Polynomial.X + Polynomial.C ((k : ℂ) / (a : ℂ)))
  have hreal : ∀ x : ℝ, lhs.eval (x : ℂ) = rhs.eval (x : ℂ) := by
    intro x
    have hr := bernoulliFun_satisfiesRaabe n ha x
    have hrc : ((bernoulliFun n ((a : ℝ) * x) : ℝ) : ℂ) =
        (((a : ℝ) ^ ((n : ℤ) - 1) *
          ∑ k ∈ Finset.range a, bernoulliFun n (x + (k : ℝ) / (a : ℝ)) : ℝ) : ℂ) :=
      congrArg Complex.ofReal hr
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_div,
      ← bernoulliPolyC_eval_ofReal] at hrc
    simpa [lhs, rhs, Polynomial.eval_comp, Polynomial.eval_finsetSum] using hrc
  have hinf : Set.Infinite (Set.range (Complex.ofReal : ℝ → ℂ)) :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  exact Polynomial.eq_of_infinite_eval_eq lhs rhs
    (hinf.mono (by rintro _ ⟨x, rfl⟩; exact hreal x))

/-- Pointwise Raabe identity for `bernoulliPolyC n` on $\mathbb{C}$. -/
theorem bernoulliPolyC_eval_satisfiesRaabe (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    SatisfiesRaabe ℂ n a (fun z ↦ (bernoulliPolyC n).eval z) :=
  (polySatisfiesRaabe_iff_eval n a (bernoulliPolyC n)).mp (bernoulliPolyC_satisfiesRaabe n ha)

/-- Carlitz's generalized symmetric multiplication identity:
$a^{n - 1} \sum_{k = 0}^{a - 1} B_n(x/a + b k / a) = b^{n - 1} \sum_{\ell = 0}^{b - 1}
B_n(x/b + a \ell / b)$ for all $n \in \mathbb{N}_0$ and integers $a, b \ge 1$. -/
theorem carlitz_bernoulli_symm (n : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℝ) :
    (a : ℝ) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range a, bernoulliFun n (x / (a : ℝ) + (b : ℝ) * (k : ℝ) / (a : ℝ)) =
      (b : ℝ) ^ ((n : ℤ) - 1) *
        ∑ l ∈ Finset.range b, bernoulliFun n (x / (b : ℝ) + (a : ℝ) * (l : ℝ) / (b : ℝ)) := by
  have expand (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
      (p : ℝ) ^ ((n : ℤ) - 1) *
          ∑ k ∈ Finset.range p, bernoulliFun n (x / (p : ℝ) + (q : ℝ) * (k : ℝ) / (p : ℝ)) =
        ((p : ℝ) * (q : ℝ)) ^ ((n : ℤ) - 1) *
          ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range q,
            bernoulliFun n ((x + (q : ℝ) * (k : ℝ) + (p : ℝ) * (l : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ k ∈ Finset.range p,
        bernoulliFun n (x / (p : ℝ) + (q : ℝ) * (k : ℝ) / (p : ℝ)) =
          (q : ℝ) ^ ((n : ℤ) - 1) *
            ∑ l ∈ Finset.range q,
              bernoulliFun n
                ((x + (q : ℝ) * (k : ℝ) + (p : ℝ) * (l : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
      intro k _
      have harg : x / (p : ℝ) + (q : ℝ) * (k : ℝ) / (p : ℝ) =
          (q : ℝ) * ((x + (q : ℝ) * (k : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
        field_simp
      rw [harg, bernoulliFun_satisfiesRaabe n hq]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [← mul_assoc, mul_zpow]
  rw [expand a b ha hb, expand b a hb ha, mul_comm (a : ℝ) (b : ℝ), Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ring

/-! ### Vector space of solutions -/

/-- For any field $\mathbb{k}$ and $n, a \in \mathbb{N}_0$, the solutions $f : \mathbb{k} \to
\mathbb{k}$ of $(\mathbb{E}_{n, a})$ form a $\mathbb{k}$-submodule of $\mathbb{k} \to
\mathbb{k}$. -/
def raabeSubmodule (𝕜 : Type*) [Field 𝕜] (n a : ℕ) : Submodule 𝕜 (𝕜 → 𝕜) where
  carrier := {f : 𝕜 → 𝕜 | SatisfiesRaabe 𝕜 n a f}
  zero_mem' x := by simp
  add_mem' hf hg x := by
    simp only [Pi.add_apply, satisfiesRaabe_apply hf, satisfiesRaabe_apply hg,
      Finset.sum_add_distrib, mul_add]
  smul_mem' c f hf x := by
    simp only [Pi.smul_apply, smul_eq_mul, satisfiesRaabe_apply hf, ← Finset.mul_sum]
    ring

@[simp]
theorem mem_raabeSubmodule_iff {𝕜 : Type*} [Field 𝕜] (n a : ℕ) (f : 𝕜 → 𝕜) :
    f ∈ raabeSubmodule 𝕜 n a ↔ SatisfiesRaabe 𝕜 n a f :=
  Iff.rfl

/-- Real vector space of functions $f : \mathbb{R} \to \mathbb{R}$ solving $(\mathbb{E}_{n, a})$. -/
def raabeSubmodule_real (n a : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  raabeSubmodule ℝ n a

/-- Complex vector space of functions $f : \mathbb{C} \to \mathbb{C}$ solving
$(\mathbb{E}_{n, a})$. -/
def raabeSubmodule_complex (n a : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  raabeSubmodule ℂ n a

/-! ### Closure under differentiation -/

/-- If $n, a \ge 1$ and a differentiable function $f : \mathbb{k} \to \mathbb{k}$ over a
characteristic-zero nontrivially normed field solves $(\mathbb{E}_{n, a})$, then its derivative
$f'$ solves $(\mathbb{E}_{n - 1, a})$. -/
theorem SatisfiesRaabe.deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    {f : 𝕜 → 𝕜} (hdiff : Differentiable 𝕜 f) (hf : SatisfiesRaabe 𝕜 n a f) :
    SatisfiesRaabe 𝕜 (n - 1) a (_root_.deriv f) := by
  intro x
  have ha0 : (a : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : HasDerivAt (fun t : 𝕜 ↦ f ((a : 𝕜) * t))
      (_root_.deriv f ((a : 𝕜) * x) * (a : 𝕜)) x := by
    have hc := (hdiff ((a : 𝕜) * x)).hasDerivAt.comp x (hasDerivAt_const_mul (a : 𝕜))
    simpa [Function.comp_def, mul_comm] using hc
  have h2 : HasDerivAt
      (fun t : 𝕜 ↦ (a : 𝕜) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range a, f (t + (k : 𝕜) / (a : 𝕜)))
      ((a : 𝕜) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range a, _root_.deriv f (x + (k : 𝕜) / (a : 𝕜))) x := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
    have hc := (hdiff (x + (k : 𝕜) / (a : 𝕜))).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const ((k : 𝕜) / (a : 𝕜)))
    simpa [Function.comp_def] using hc
  have heq : (fun t : 𝕜 ↦ f ((a : 𝕜) * t)) =
      (fun t : 𝕜 ↦ (a : 𝕜) ^ ((n : ℤ) - 1) *
        ∑ k ∈ Finset.range a, f (t + (k : 𝕜) / (a : 𝕜))) :=
    funext hf
  rw [heq] at h1
  have hderiv_eq := h1.unique h2
  have hpow : (a : 𝕜) ^ ((n : ℤ) - 1) = (a : 𝕜) * (a : 𝕜) ^ (((n - 1 : ℕ) : ℤ) - 1) := by
    have hcast : (((n - 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 2 := by omega
    rw [hcast, ← zpow_one_add₀ ha0]
    congr 1
    omega
  rw [hpow] at hderiv_eq
  apply mul_left_cancel₀ ha0
  calc (a : 𝕜) * _root_.deriv f ((a : 𝕜) * x)
      = _root_.deriv f ((a : 𝕜) * x) * (a : 𝕜) := mul_comm _ _
    _ = (a : 𝕜) * ((a : 𝕜) ^ (((n - 1 : ℕ) : ℤ) - 1) *
          ∑ k ∈ Finset.range a, _root_.deriv f (x + (k : 𝕜) / (a : 𝕜))) := by
        rw [← mul_assoc]; exact hderiv_eq

/-- Iterated differentiation of Raabe solutions: if $f$ solves $(\mathbb{E}_{n, a})$ ($a \ge 1$)
and has differentiable derivatives of orders $< m$ with $m \le n$, then `iteratedDeriv m f` solves
$(\mathbb{E}_{n - m, a})$. -/
theorem SatisfiesRaabe.iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {n a : ℕ} (ha : 1 ≤ a) {f : 𝕜 → 𝕜} (hf : SatisfiesRaabe 𝕜 n a f) :
    ∀ {m : ℕ}, m ≤ n → (∀ j < m, Differentiable 𝕜 (_root_.iteratedDeriv j f)) →
      SatisfiesRaabe 𝕜 (n - m) a (_root_.iteratedDeriv m f)
  | 0, _, _ => by simpa using hf
  | m + 1, hm, hdiff => by
    have hm1 : 1 ≤ n - m := by omega
    rw [iteratedDeriv_succ, Nat.sub_succ]
    refine SatisfiesRaabe.deriv hm1 ha (hdiff m (by omega)) ?_
    exact hf.iteratedDeriv ha (by omega) (fun j hj ↦ hdiff j (by omega))

/-! ### Multiplicativity in the parameter $a$ -/

/-- If $f : \mathbb{k} \to \mathbb{k}$ solves both $(\mathbb{E}_{n, a})$ and $(\mathbb{E}_{n, b})$
with $a, b \ge 1$, then $f$ solves $(\mathbb{E}_{n, a b})$. -/
theorem SatisfiesRaabe.mul {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {f : 𝕜 → 𝕜}
    (hfa : SatisfiesRaabe 𝕜 n a f) (hfb : SatisfiesRaabe 𝕜 n b f) :
    SatisfiesRaabe 𝕜 n (a * b) f := by
  intro x
  have ha0 : (a : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab0 : ((a * b : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h1 : f (((a * b : ℕ) : 𝕜) * x) =
      (a : 𝕜) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range a, f ((b : 𝕜) * x + (k : 𝕜) / (a : 𝕜)) := by
    rw [Nat.cast_mul, mul_assoc]
    exact hfa ((b : 𝕜) * x)
  have h2 : ∀ k ∈ Finset.range a,
      f ((b : 𝕜) * x + (k : 𝕜) / (a : 𝕜)) =
        (b : 𝕜) ^ ((n : ℤ) - 1) *
          ∑ l ∈ Finset.range b, f (x + ((a * l + k : ℕ) : 𝕜) / ((a * b : ℕ) : 𝕜)) := by
    intro k _
    have harg : (b : 𝕜) * x + (k : 𝕜) / (a : 𝕜) =
        (b : 𝕜) * (x + (k : 𝕜) / ((a * b : ℕ) : 𝕜)) := by
      rw [Nat.cast_mul]
      field_simp
    rw [harg, hfb (x + (k : 𝕜) / ((a * b : ℕ) : 𝕜))]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    field_simp
    ring
  rw [h1]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  have hpow : (a : 𝕜) ^ ((n : ℤ) - 1) * (b : 𝕜) ^ ((n : ℤ) - 1) =
      ((a * b : ℕ) : 𝕜) ^ ((n : ℤ) - 1) := by
    rw [Nat.cast_mul, mul_zpow]
  rw [← mul_assoc, hpow]
  congr 1
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ a * p.2 + p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2 ⊢
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ h
    rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, hp₁2⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, hp₂2⟩
    rw [Finset.mem_range] at hp₁1 hp₁2 hp₂1 hp₂2
    have h2eq : p₁.2 = p₂.2 := by
      rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq | hgt
      · exfalso; nlinarith
      · exact heq
      · exfalso; nlinarith
    refine Prod.ext ?_ h2eq
    rw [h2eq] at h
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨(r % a, r / a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (by omega)),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith))⟩, ?_⟩
    exact Nat.div_add_mod r a
  · intro p _
    rfl

/-- Iterated multiplicativity: if $f$ solves $(\mathbb{E}_{n, a})$ ($a \ge 1$), then $f$ solves
$(\mathbb{E}_{n, a^k})$ for every integer $k \ge 1$. -/
theorem SatisfiesRaabe.pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n a : ℕ}
    (ha : 1 ≤ a) {f : 𝕜 → 𝕜} (hf : SatisfiesRaabe 𝕜 n a f) :
    ∀ {k : ℕ}, 1 ≤ k → SatisfiesRaabe 𝕜 n (a ^ k) f
  | 1, _ => by simpa using hf
  | k + 2, _ => by
    rw [pow_succ]
    exact (hf.pow ha (by omega)).mul (one_le_pow₀ ha) ha hf

/-- For fixed $n \in \mathbb{N}_0$, if $f$ solves $(\mathbb{E}_{n, p})$ for every prime $p$, then
$f$ solves $(\mathbb{E}_{n, a})$ for every integer $a \ge 1$. -/
theorem satisfiesRaabe_of_prime {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ} {f : 𝕜 → 𝕜}
    (hp : ∀ p : ℕ, p.Prime → SatisfiesRaabe 𝕜 n p f) :
    ∀ {a : ℕ}, 1 ≤ a → SatisfiesRaabe 𝕜 n a f := by
  intro a ha
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases eq_or_lt_of_le ha with rfl | ha2
    · intro x
      simp
    · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      obtain ⟨b, rfl⟩ := hp_dvd
      have hb : 1 ≤ b := by
        by_contra hb0
        simp only [not_le, Nat.lt_one_iff] at hb0
        subst hb0
        simp at ha2
      have hb_lt : b < p * b := by nlinarith [hp_prime.one_lt]
      exact (hp p hp_prime).mul hp_prime.one_lt.le hb (ih b hb_lt hb)

/-- Equivalence between solving $(\mathbb{E}_{n, a})$ for all integers $a \ge 1$ and solving
$(\mathbb{E}_{n, p})$ for all primes $p$. -/
theorem satisfiesRaabe_forall_iff_prime {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n : ℕ) (f : 𝕜 → 𝕜) :
    (∀ a : ℕ, 1 ≤ a → SatisfiesRaabe 𝕜 n a f) ↔
      ∀ p : ℕ, p.Prime → SatisfiesRaabe 𝕜 n p f :=
  ⟨fun h p hp ↦ h p hp.one_lt.le, fun h _ ha ↦ satisfiesRaabe_of_prime h ha⟩

end Papers.arxiv_2303_14492
