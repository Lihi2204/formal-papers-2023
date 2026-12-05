module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Mullahasanoglu, "Liouville
   integrable binomial Hamiltonian system", arXiv:2304.04500 (v1),
   https://arxiv.org/abs/2304.04500. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04500.BinomialModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variational Derivatives, Poisson Bracket, and Complete Liouville Involution

This module formalizes the variational derivatives $\frac{\delta I_n}{\delta \pi}$ and
$\frac{\delta I_n}{\delta \phi}$ of the binomial integrals of motion
$I_n = \int_{x_0}^{x_1} (c\pi\phi' + a\pi + b\phi')^n\,dx$, the field-theoretic Poisson bracket
$\{I_n, I_m\}$, its exact total-derivative expansion
$$\frac{\partial (W^n)}{\partial \pi}\partial_x\frac{\partial (W^m)}{\partial \phi'}
  - \frac{\partial (W^m)}{\partial \pi}\partial_x\frac{\partial (W^n)}{\partial \phi'}
  = \partial_x\left[\frac{(m-n)mnc}{m+n-1} W^{m+n-1} +
    \frac{(m-n)mnab}{m+n-2} W^{m+n-2}\right],$$
and complete Liouville involution $\{I_n, I_m\} = 0$ for all $n, m \ge 1$ under matching boundary
flux, together with an explicit non-trivial periodic witness at $a = b = c = 1$.

## Main declarations

- `Papers.arxiv_2304_04500.varDerivPi`, `Papers.arxiv_2304_04500.varDerivPhiPre`,
  `Papers.arxiv_2304_04500.varDerivPhiPre_dx`, `Papers.arxiv_2304_04500.varDerivPhi`:
  variational derivatives $\frac{\delta I_n}{\delta \pi} = n W^{n-1}(c\phi' + a)$ and
  $\frac{\delta I_n}{\delta \phi} = -\frac{d}{dx}\big(n W^{n-1}(c\pi + b)\big)$.
- `Papers.arxiv_2304_04500.poissonBracketIntegrand`,
  `Papers.arxiv_2304_04500.poissonBracketReducedIntegrand`,
  `Papers.arxiv_2304_04500.poissonBracket`, `Papers.arxiv_2304_04500.poissonBracket_antisymm`,
  `Papers.arxiv_2304_04500.poissonBracket_self`: canonical field-theoretic Poisson bracket and
  its antisymmetry.
- `Papers.arxiv_2304_04500.poissonInvolutionFlux`,
  `Papers.arxiv_2304_04500.hasDerivAt_poissonInvolutionFlux`: exact pointwise total-derivative
  flux whose spatial derivative equals `poissonBracketReducedIntegrand` (the negative of
  `poissonBracketIntegrand`), matching Eqs. (17)–(18), for all $n, m \ge 1$ with $m + n \ge 3$.
- `Papers.arxiv_2304_04500.poissonBracket_eq_zero`: complete Liouville involution
  $\{I_n, I_m\} = 0$ for all $n, m \ge 1$ under matching boundary flux.
- `Papers.arxiv_2304_04500.periodicSinCos_poissonBracket_eq_zero`,
  `Papers.arxiv_2304_04500.periodicSinCos_hamiltonian_pos`: non-trivial $2\pi$-periodic witness
  at $a = b = c = 1$ with strictly positive Hamiltonian and mutually commuting integrals of motion.

## Source correspondence

Source file: `main.tex` (`arXiv:2304.04500v1`, Section 2):

- Eqs. (16)–(17) (`main.tex`, lines 185–197): `varDerivPi`, `varDerivPhiPre`,
  `varDerivPhiPre_dx`, `varDerivPhi`, `poissonBracketIntegrand`,
  `poissonBracketReducedIntegrand`, `poissonBracketIntegrand_eq_neg_reduced`, `poissonBracket`,
  `poissonBracket_antisymm`, `poissonBracket_self`.
- Eq. (18) and conclusion (`main.tex`, lines 198–208): `poissonInvolutionFlux`,
  `hasDerivAt_poissonInvolutionFlux`, `poissonBracket_eq_zero`.
-/

public section

namespace Papers.arxiv_2304_04500

/-! ### Variational derivatives of $I_n$ -/

/-- Partial derivative $\frac{\partial (W^n)}{\partial \pi} = n W^{n-1} (c \phi' + a)$, equal to
the variational derivative $\frac{\delta I_n}{\delta \pi}$. -/
def varDerivPi (a b c : ℝ) (n : ℕ) (π φ' : ℝ) : ℝ :=
  (n : ℝ) * binomialWeight a b c π φ' ^ (n - 1) * (c * φ' + a)

/-- Partial derivative $\frac{\partial (W^n)}{\partial \phi'} = n W^{n-1} (c \pi + b)$ prior to
spatial differentiation. -/
def varDerivPhiPre (a b c : ℝ) (n : ℕ) (π φ' : ℝ) : ℝ :=
  (n : ℝ) * binomialWeight a b c π φ' ^ (n - 1) * (c * π + b)

/-- Analytic verification that `varDerivPi` is $\partial_\pi (W^n)$. -/
theorem hasDerivAt_binomialWeight_pow_pi (a b c : ℝ) (n : ℕ) (π₀ φ' : ℝ) :
    HasDerivAt (fun p ↦ binomialWeight a b c p φ' ^ n) (varDerivPi a b c n π₀ φ') π₀ := by
  have hw : HasDerivAt (fun p ↦ binomialWeight a b c p φ') (c * φ' + a) π₀ := by
    have h1 : HasDerivAt (fun p ↦ (c * φ' + a) * p + b * φ') (c * φ' + a) π₀ := by
      simpa using ((hasDerivAt_id π₀).const_mul (c * φ' + a)).add_const (b * φ')
    convert h1 using 1
    ext p
    rw [binomialWeight_def]
    ring
  convert hw.pow n using 1
  rw [varDerivPi]

/-- Analytic verification that `varDerivPhiPre` is $\partial_{\phi'} (W^n)$. -/
theorem hasDerivAt_binomialWeight_pow_phi' (a b c : ℝ) (n : ℕ) (π φ'₀ : ℝ) :
    HasDerivAt (fun q ↦ binomialWeight a b c π q ^ n) (varDerivPhiPre a b c n π φ'₀) φ'₀ := by
  have hw : HasDerivAt (fun q ↦ binomialWeight a b c π q) (c * π + b) φ'₀ := by
    have h1 : HasDerivAt (fun q ↦ (c * π + b) * q + a * π) (c * π + b) φ'₀ := by
      simpa using ((hasDerivAt_id φ'₀).const_mul (c * π + b)).add_const (a * π)
    convert h1 using 1
    ext q
    rw [binomialWeight_def]
    ring
  convert hw.pow n using 1
  rw [varDerivPhiPre]

/-- Total spatial derivative $\frac{d}{dx}\big(n W^{n-1} (c \pi + b)\big)$ evaluated at
$(\pi, \phi', \pi', \phi'')$. -/
def varDerivPhiPre_dx (a b c : ℝ) (n : ℕ) (π φ' π' φ'' : ℝ) : ℝ :=
  (n : ℝ) * ((n - 1 : ℕ) : ℝ) * binomialWeight a b c π φ' ^ (n - 2) *
      (c * π' * φ' + c * π * φ'' + a * π' + b * φ'') * (c * π + b) +
    (n : ℝ) * binomialWeight a b c π φ' ^ (n - 1) * (c * π')

/-- Analytic verification that `varDerivPhiPre_dx` is the spatial derivative of
$x \mapsto \frac{\partial (W^n)}{\partial \phi'}(\pi(x), \phi'(x))$. -/
theorem hasDerivAt_varDerivPhiPre (a b c : ℝ) (n : ℕ) {π φ' : ℝ → ℝ} {x π_x φ''_x : ℝ}
    (hπ : HasDerivAt π π_x x) (hφ' : HasDerivAt φ' φ''_x x) :
    HasDerivAt (fun y ↦ varDerivPhiPre a b c n (π y) (φ' y))
      (varDerivPhiPre_dx a b c n (π x) (φ' x) π_x φ''_x) x := by
  have hw : HasDerivAt (fun y ↦ binomialWeight a b c (π y) (φ' y))
      (c * π_x * φ' x + c * π x * φ''_x + a * π_x + b * φ''_x) x := by
    convert ((hπ.const_mul c).mul hφ').add ((hπ.const_mul a).add (hφ'.const_mul b)) using 1
    · ext y
      simp only [Pi.add_apply, Pi.mul_apply, binomialWeight_def]
      ring
    · ring
  have hpow : HasDerivAt (fun y ↦ (n : ℝ) * binomialWeight a b c (π y) (φ' y) ^ (n - 1))
      ((n : ℝ) * (((n - 1 : ℕ) : ℝ) * binomialWeight a b c (π x) (φ' x) ^ (n - 2) *
        (c * π_x * φ' x + c * π x * φ''_x + a * π_x + b * φ''_x))) x := by
    have hp : HasDerivAt (fun y ↦ binomialWeight a b c (π y) (φ' y) ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * binomialWeight a b c (π x) (φ' x) ^ (n - 1 - 1) *
          (c * π_x * φ' x + c * π x * φ''_x + a * π_x + b * φ''_x)) x := by
      convert hw.pow (n - 1) using 1
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hp
    exact hp.const_mul (n : ℝ)
  have hlin : HasDerivAt (fun y ↦ c * π y + b) (c * π_x) x :=
    (hπ.const_mul c).add_const b
  convert hpow.mul hlin using 1
  · ext y
    simp only [Pi.mul_apply, varDerivPhiPre]
  · rw [varDerivPhiPre_dx]
    ring

/-- Variational derivative $\frac{\delta I_n}{\delta \phi} =
-\frac{d}{dx}\big(\frac{\partial (W^n)}{\partial \phi'}\big)$. -/
def varDerivPhi (a b c : ℝ) (n : ℕ) (π φ' π' φ'' : ℝ) : ℝ :=
  -varDerivPhiPre_dx a b c n π φ' π' φ''

/-! ### Field-theoretic Poisson bracket and exact involution flux -/

/-- Integrand $\frac{\delta I_n}{\delta \pi}\frac{\delta I_m}{\delta \phi} -
\frac{\delta I_m}{\delta \pi}\frac{\delta I_n}{\delta \phi}$ of the Poisson bracket
$\{I_n, I_m\}$. -/
def poissonBracketIntegrand (a b c : ℝ) (n m : ℕ) (π φ' π' φ'' : ℝ) : ℝ :=
  varDerivPi a b c n π φ' * varDerivPhi a b c m π φ' π' φ'' -
    varDerivPi a b c m π φ' * varDerivPhi a b c n π φ' π' φ''

/-- Reduced first-order integrand
$\frac{\partial I_n}{\partial \pi}\frac{d}{dx}\big(\frac{\partial I_m}{\partial \phi'}\big) -
\frac{\partial I_m}{\partial \pi}\frac{d}{dx}\big(\frac{\partial I_n}{\partial \phi'}\big)$. -/
def poissonBracketReducedIntegrand (a b c : ℝ) (n m : ℕ) (π φ' π' φ'' : ℝ) : ℝ :=
  varDerivPi a b c n π φ' * varDerivPhiPre_dx a b c m π φ' π' φ'' -
    varDerivPi a b c m π φ' * varDerivPhiPre_dx a b c n π φ' π' φ''

/-- Relation between the Euler–Lagrange Poisson bracket integrand and the reduced integrand. -/
theorem poissonBracketIntegrand_eq_neg_reduced (a b c : ℝ) (n m : ℕ) (π φ' π' φ'' : ℝ) :
    poissonBracketIntegrand a b c n m π φ' π' φ'' =
      -poissonBracketReducedIntegrand a b c n m π φ' π' φ'' := by
  simp only [poissonBracketIntegrand, poissonBracketReducedIntegrand, varDerivPhi]
  ring

/-- The field-theoretic Poisson bracket $\{I_n, I_m\}$ on $[x_0, x_1]$. -/
noncomputable def poissonBracket (a b c : ℝ) (π φ' π' φ'' : ℝ → ℝ) (x₀ x₁ : ℝ)
    (n m : ℕ) : ℝ :=
  ∫ x in x₀..x₁, poissonBracketIntegrand a b c n m (π x) (φ' x) (π' x) (φ'' x)

/-- Antisymmetry $\{I_n, I_m\} = -\{I_m, I_n\}$ of the Poisson bracket. -/
theorem poissonBracket_antisymm (a b c : ℝ) (π φ' π' φ'' : ℝ → ℝ) (x₀ x₁ : ℝ) (n m : ℕ) :
    poissonBracket a b c π φ' π' φ'' x₀ x₁ n m =
      -poissonBracket a b c π φ' π' φ'' x₀ x₁ m n := by
  simp only [poissonBracket, poissonBracketIntegrand]
  have hneg :
      (fun x ↦ varDerivPi a b c n (π x) (φ' x) *
          varDerivPhi a b c m (π x) (φ' x) (π' x) (φ'' x) -
        varDerivPi a b c m (π x) (φ' x) *
          varDerivPhi a b c n (π x) (φ' x) (π' x) (φ'' x)) =
      fun x ↦ -(varDerivPi a b c m (π x) (φ' x) *
          varDerivPhi a b c n (π x) (φ' x) (π' x) (φ'' x) -
        varDerivPi a b c n (π x) (φ' x) *
          varDerivPhi a b c m (π x) (φ' x) (π' x) (φ'' x)) := by
    ext x
    ring
  rw [hneg, intervalIntegral.integral_neg]

/-- Vanishing $\{I_n, I_n\} = 0$ on the diagonal. -/
@[simp]
theorem poissonBracket_self (a b c : ℝ) (π φ' π' φ'' : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    poissonBracket a b c π φ' π' φ'' x₀ x₁ n n = 0 := by
  simp [poissonBracket, poissonBracketIntegrand]

/-- Exact total-derivative primitive
$\Psi_{n,m}(w) = \frac{(m - n) m n c}{m + n - 1} w^{m + n - 1} +
\frac{(m - n) m n a b}{m + n - 2} w^{m + n - 2}$
whose $x$-derivative equals the reduced Poisson bracket integrand for $m + n \ge 3$. -/
noncomputable def poissonInvolutionFlux (a b c : ℝ) (n m : ℕ) (w : ℝ) : ℝ :=
  ((m : ℝ) - (n : ℝ)) * (m : ℝ) * (n : ℝ) * c / ((m : ℝ) + (n : ℝ) - 1) * w ^ (m + n - 1) +
    ((m : ℝ) - (n : ℝ)) * (m : ℝ) * (n : ℝ) * a * b / ((m : ℝ) + (n : ℝ) - 2) * w ^ (m + n - 2)

private lemma poissonBracketReducedIntegrand_algebra (a b c : ℝ) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : 3 ≤ m + n) (π φ' π_x φ''_x : ℝ) :
    poissonBracketReducedIntegrand a b c n m π φ' π_x φ''_x =
      ((m : ℝ) - (n : ℝ)) * (m : ℝ) * (n : ℝ) *
        (c * binomialWeight a b c π φ' ^ (m + n - 2) +
          a * b * binomialWeight a b c π φ' ^ (m + n - 3)) *
        (c * π_x * φ' + c * π * φ''_x + a * π_x + b * φ''_x) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  set W := binomialWeight a b c π φ'
  set W' := c * π_x * φ' + c * π * φ''_x + a * π_x + b * φ''_x
  have h1 : (q + 1 + (p + 1) - 2) = q + p := by omega
  have h2 : (q + 1 + (p + 1) - 3) = q + p - 1 := by omega
  rw [h1, h2]
  simp only [poissonBracketReducedIntegrand, varDerivPi, varDerivPhiPre_dx, Nat.add_sub_cancel]
  have hW : c * π * φ' + a * π + b * φ' = W := (binomialWeight_def a b c π φ').symm
  have hprod : (c * φ' + a) * (c * π + b) = c * W + a * b := by
    rw [← hW]
    ring
  cases p with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [zero_add, Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
    have hpow : W ^ (r + 1) = W ^ r * W := pow_succ W r
    calc
      (1 : ℝ) * (c * φ' + a) *
          (((r : ℝ) + 1 + 1) * ((r : ℝ) + 1) * W ^ r * W' * (c * π + b) +
            ((r : ℝ) + 1 + 1) * W ^ (r + 1) * (c * π_x)) -
        ((r : ℝ) + 1 + 1) * W ^ (r + 1) * (c * φ' + a) * (1 * (c * π_x))
        = ((r : ℝ) + 1 + 1) * ((r : ℝ) + 1) * W ^ r * ((c * φ' + a) * (c * π + b)) * W' := by
          ring
      _ = ((r : ℝ) + 1 + 1) * ((r : ℝ) + 1) * W ^ r * (c * W + a * b) * W' := by
          rw [hprod]
      _ = (((r : ℝ) + 1 + 1) - 1) * ((r : ℝ) + 1 + 1) * 1 *
            (c * (W ^ r * W) + a * b * W ^ r) * W' := by
          ring
      _ = (((r : ℝ) + 1 + 1) - 1) * ((r : ℝ) + 1 + 1) * 1 *
            (c * W ^ (r + 1) + a * b * W ^ r) * W' := by
          rw [hpow]
      _ = (((r : ℝ) + 1 + 1) - 1) * ((r : ℝ) + 1 + 1) *
            (c * W ^ (r + 1) + a * b * W ^ r) * W' := by
          ring
  | succ p' =>
    cases q with
    | zero =>
      simp only [zero_add, Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul,
        pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
      have hpow : W ^ (p' + 1) = W ^ p' * W := pow_succ W p'
      calc
        ((p' : ℝ) + 1 + 1) * W ^ (p' + 1) * (c * φ' + a) * (1 * (c * π_x)) -
          1 * (c * φ' + a) *
            (((p' : ℝ) + 1 + 1) * ((p' : ℝ) + 1) * W ^ p' * W' * (c * π + b) +
              ((p' : ℝ) + 1 + 1) * W ^ (p' + 1) * (c * π_x))
          = -(((p' : ℝ) + 1 + 1) * ((p' : ℝ) + 1) * W ^ p' *
              ((c * φ' + a) * (c * π + b)) * W') := by
            ring
        _ = -(((p' : ℝ) + 1 + 1) * ((p' : ℝ) + 1) * W ^ p' * (c * W + a * b) * W') := by
            rw [hprod]
        _ = (1 - ((p' : ℝ) + 1 + 1)) * 1 * ((p' : ℝ) + 1 + 1) *
              (c * (W ^ p' * W) + a * b * W ^ p') * W' := by
            ring
        _ = (1 - ((p' : ℝ) + 1 + 1)) * 1 * ((p' : ℝ) + 1 + 1) *
              (c * W ^ (p' + 1) + a * b * W ^ p') * W' := by
            rw [hpow]
        _ = (1 - ((p' : ℝ) + 1 + 1)) * ((p' : ℝ) + 1 + 1) *
              (c * W ^ (p' + 1) + a * b * W ^ p') * W' := by
            ring
    | succ q' =>
      have hsubq : q' + 1 + 1 - 2 = q' := by omega
      have hsubp : p' + 1 + 1 - 2 = p' := by omega
      have hsubqp : q' + 1 + (p' + 1) - 1 = q' + p' + 1 := by omega
      have hexp2 : q' + p' + 2 = q' + 1 + (p' + 1) := by omega
      rw [hsubq, hsubp, hsubqp]
      have hpowq : W ^ (q' + 1) = W ^ q' * W := pow_succ W q'
      have hpowp : W ^ (p' + 1) = W ^ p' * W := pow_succ W p'
      have hpowqp : W ^ (q' + p' + 2) = W ^ (q' + p' + 1) * W := pow_succ W (q' + p' + 1)
      have hpow1 : W ^ (p' + 1) * W ^ q' = W ^ (q' + p' + 1) := by
        rw [← pow_add]
        ring_nf
      have hpow2 : W ^ (q' + 1) * W ^ p' = W ^ (q' + p' + 1) := by
        rw [← pow_add]
        ring_nf
      push_cast
      calc
        ((p' : ℝ) + 1 + 1) * W ^ (p' + 1) * (c * φ' + a) *
            (((q' : ℝ) + 1 + 1) * ((q' : ℝ) + 1) * W ^ q' * W' * (c * π + b) +
              ((q' : ℝ) + 1 + 1) * W ^ (q' + 1) * (c * π_x)) -
          ((q' : ℝ) + 1 + 1) * W ^ (q' + 1) * (c * φ' + a) *
            (((p' : ℝ) + 1 + 1) * ((p' : ℝ) + 1) * W ^ p' * W' * (c * π + b) +
              ((p' : ℝ) + 1 + 1) * W ^ (p' + 1) * (c * π_x))
          = ((p' : ℝ) + 1 + 1) * ((q' : ℝ) + 1 + 1) *
              (((q' : ℝ) + 1) * (W ^ (p' + 1) * W ^ q') -
                ((p' : ℝ) + 1) * (W ^ (q' + 1) * W ^ p')) *
              ((c * φ' + a) * (c * π + b)) * W' +
            ((p' : ℝ) + 1 + 1) * ((q' : ℝ) + 1 + 1) * (c * φ' + a) * (c * π_x) *
              (W ^ (p' + 1) * W ^ (q' + 1) - W ^ (q' + 1) * W ^ (p' + 1)) := by
            ring
        _ = ((p' : ℝ) + 1 + 1) * ((q' : ℝ) + 1 + 1) *
              (((q' : ℝ) + 1) * W ^ (q' + p' + 1) - ((p' : ℝ) + 1) * W ^ (q' + p' + 1)) *
              (c * W + a * b) * W' := by
            rw [hpow1, hpow2, hprod]
            ring
        _ = (((q' : ℝ) + 1 + 1) - ((p' : ℝ) + 1 + 1)) *
              ((q' : ℝ) + 1 + 1) * ((p' : ℝ) + 1 + 1) *
              (c * (W ^ (q' + p' + 1) * W) + a * b * W ^ (q' + p' + 1)) * W' := by
            ring
        _ = (((q' : ℝ) + 1 + 1) - ((p' : ℝ) + 1 + 1)) *
              ((q' : ℝ) + 1 + 1) * ((p' : ℝ) + 1 + 1) *
              (c * W ^ (q' + 1 + (p' + 1)) + a * b * W ^ (q' + p' + 1)) * W' := by
            rw [← hpowqp, hexp2]

/-- Pointwise total-derivative identity for the Poisson bracket integrand: for all $n, m \ge 1$
with $m + n \ge 3$, the spatial derivative of `poissonInvolutionFlux` equals
`poissonBracketReducedIntegrand`. -/
theorem hasDerivAt_poissonInvolutionFlux (a b c : ℝ) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : 3 ≤ m + n)
    {π φ' : ℝ → ℝ} {x π_x φ''_x : ℝ}
    (hπ : HasDerivAt π π_x x) (hφ' : HasDerivAt φ' φ''_x x) :
    HasDerivAt (fun y ↦ poissonInvolutionFlux a b c n m (binomialWeight a b c (π y) (φ' y)))
      (poissonBracketReducedIntegrand a b c n m (π x) (φ' x) π_x φ''_x) x := by
  have hw : HasDerivAt (fun y ↦ binomialWeight a b c (π y) (φ' y))
      (c * π_x * φ' x + c * π x * φ''_x + a * π_x + b * φ''_x) x := by
    convert ((hπ.const_mul c).mul hφ').add ((hπ.const_mul a).add (hφ'.const_mul b)) using 1
    · ext y
      simp only [Pi.add_apply, Pi.mul_apply, binomialWeight_def]
      ring
    · ring
  set W0 := binomialWeight a b c (π x) (φ' x)
  set W' := c * π_x * φ' x + c * π x * φ''_x + a * π_x + b * φ''_x
  have hpow1 : HasDerivAt (fun y ↦ binomialWeight a b c (π y) (φ' y) ^ (m + n - 1))
      (((m + n - 1 : ℕ) : ℝ) * W0 ^ (m + n - 2) * W') x := by
    have hp := hw.pow (m + n - 1)
    have hsub : m + n - 1 - 1 = m + n - 2 := by omega
    rw [hsub] at hp
    exact hp
  have hpow2 : HasDerivAt (fun y ↦ binomialWeight a b c (π y) (φ' y) ^ (m + n - 2))
      (((m + n - 2 : ℕ) : ℝ) * W0 ^ (m + n - 3) * W') x := by
    have hp := hw.pow (m + n - 2)
    have hsub : m + n - 2 - 1 = m + n - 3 := by omega
    rw [hsub] at hp
    exact hp
  have hflux : HasDerivAt
      (fun y ↦ poissonInvolutionFlux a b c n m (binomialWeight a b c (π y) (φ' y)))
      (((m : ℝ) - (n : ℝ)) * (m : ℝ) * (n : ℝ) * c / ((m : ℝ) + (n : ℝ) - 1) *
          (((m + n - 1 : ℕ) : ℝ) * W0 ^ (m + n - 2) * W') +
        ((m : ℝ) - (n : ℝ)) * (m : ℝ) * (n : ℝ) * a * b / ((m : ℝ) + (n : ℝ) - 2) *
          (((m + n - 2 : ℕ) : ℝ) * W0 ^ (m + n - 3) * W')) x :=
    (hpow1.const_mul (((m : ℝ) - (n : ℝ)) * (m : ℝ) * (n : ℝ) * c /
      ((m : ℝ) + (n : ℝ) - 1))).add
      (hpow2.const_mul (((m : ℝ) - (n : ℝ)) * (m : ℝ) * (n : ℝ) * a * b /
        ((m : ℝ) + (n : ℝ) - 2)))
  convert hflux using 1
  rw [poissonBracketReducedIntegrand_algebra a b c hn hm hmn]
  obtain ⟨k, hk⟩ : ∃ k, m + n = k + 3 := ⟨m + n - 3, by omega⟩
  have hk_real : (m : ℝ) + (n : ℝ) = (k : ℝ) + 3 := by exact_mod_cast hk
  have hsub1 : m + n - 1 = k + 2 := by omega
  have hsub2 : m + n - 2 = k + 1 := by omega
  have hsub3 : m + n - 3 = k := by omega
  rw [hsub1, hsub2, hsub3]
  have hd1 : (m : ℝ) + (n : ℝ) - 1 ≠ 0 := by linarith
  have hd2 : (m : ℝ) + (n : ℝ) - 2 ≠ 0 := by linarith
  have hc1 : ((k + 2 : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) - 1 := by push_cast; linarith
  have hc2 : ((k + 1 : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) - 2 := by push_cast; linarith
  rw [hc1, hc2]
  field_simp [hd1, hd2]
  ring

/-! ### Complete Liouville involution theorem -/

/-- Complete Liouville involution $\{I_n, I_m\} = 0$ for all $n, m \ge 1$ whenever $(\pi, \phi')$
are differentiable on $[x_0, x_1]$ with matching boundary values $W(x_1) = W(x_0)$ (such as
periodic or vanishing boundary conditions). -/
theorem poissonBracket_eq_zero (a b c : ℝ) {π φ' π' φ'' : ℝ → ℝ} {x₀ x₁ : ℝ}
    (hx₀₁ : x₀ ≤ x₁) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hπ : ∀ x ∈ Set.Icc x₀ x₁, HasDerivAt π (π' x) x)
    (hφ' : ∀ x ∈ Set.Icc x₀ x₁, HasDerivAt φ' (φ'' x) x)
    (hint : IntervalIntegrable
      (fun x ↦ poissonBracketReducedIntegrand a b c n m (π x) (φ' x) (π' x) (φ'' x))
      MeasureTheory.volume x₀ x₁)
    (hbc : binomialWeight a b c (π x₁) (φ' x₁) = binomialWeight a b c (π x₀) (φ' x₀)) :
    poissonBracket a b c π φ' π' φ'' x₀ x₁ n m = 0 := by
  by_cases hmn : 3 ≤ m + n
  · have hderiv : ∀ x ∈ Set.uIcc x₀ x₁,
        HasDerivAt (fun y ↦ poissonInvolutionFlux a b c n m (binomialWeight a b c (π y) (φ' y)))
          (poissonBracketReducedIntegrand a b c n m (π x) (φ' x) (π' x) (φ'' x)) x := by
      intro x hx
      rw [Set.uIcc_of_le hx₀₁] at hx
      exact hasDerivAt_poissonInvolutionFlux a b c hn hm hmn (hπ x hx) (hφ' x hx)
    have hred_zero :
        ∫ x in x₀..x₁, poissonBracketReducedIntegrand a b c n m (π x) (φ' x) (π' x) (φ'' x) =
          0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hbc, sub_self]
    have hintegrand :
        (fun x ↦ poissonBracketIntegrand a b c n m (π x) (φ' x) (π' x) (φ'' x)) =
          fun x ↦ -(poissonBracketReducedIntegrand a b c n m (π x) (φ' x) (π' x) (φ'' x)) := by
      ext x
      exact poissonBracketIntegrand_eq_neg_reduced a b c n m (π x) (φ' x) (π' x) (φ'' x)
    rw [poissonBracket, hintegrand, intervalIntegral.integral_neg, hred_zero, neg_zero]
  · have hnm_eq : n = m := by omega
    subst hnm_eq
    exact poissonBracket_self a b c π φ' π' φ'' x₀ x₁ n

/-! ### Non-trivial $2\pi$-periodic witness at $a = b = c = 1$ -/

/-- For the full nonlinear model $(a, b, c) = (1, 1, 1)$ with $2\pi$-periodic fields
$\pi(x) = \sin x$ and $\phi'(x) = \cos x$ on $[0, 2\pi]$, all integrals of motion commute:
$\{I_n, I_m\} = 0$ for all $n, m \ge 1$. -/
theorem periodicSinCos_poissonBracket_eq_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    poissonBracket 1 1 1 Real.sin Real.cos Real.cos (fun x ↦ -Real.sin x)
      0 (2 * Real.pi) n m = 0 := by
  refine poissonBracket_eq_zero 1 1 1 (by positivity) hn hm
    (fun x _ ↦ Real.hasDerivAt_sin x)
    (fun x _ ↦ Real.hasDerivAt_cos x)
    (Continuous.intervalIntegrable ?_ 0 (2 * Real.pi))
    ?_
  · simp only [poissonBracketReducedIntegrand, varDerivPi, varDerivPhiPre_dx, binomialWeight_def]
    fun_prop
  · simp [binomialWeight_def]

/-- For $(a, b, c) = (1, 1, 1)$ and $(\pi, \phi') = (\sin, \cos)$ on $[0, 2\pi]$, the
Hamiltonian $H = I_2 = \int_0^{2\pi} (\sin x \cos x + \sin x + \cos x)^2\,dx$ is strictly
positive, confirming non-triviality of the periodic witness. -/
theorem periodicSinCos_hamiltonian_pos :
    0 < binomialHamiltonian 1 1 1 Real.sin Real.cos 0 (2 * Real.pi) := by
  have hcont : Continuous (fun x ↦ binomialHamiltonianDensity 1 1 1 (Real.sin x) (Real.cos x)) := by
    simp only [binomialHamiltonianDensity_def, binomialWeight_def]
    fun_prop
  have hnonneg : ∀ x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      0 ≤ binomialHamiltonianDensity 1 1 1 (Real.sin x) (Real.cos x) := by
    intro x _
    rw [binomialHamiltonianDensity_def]
    exact sq_nonneg _
  have hpos : ∃ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < binomialHamiltonianDensity 1 1 1 (Real.sin x) (Real.cos x) := by
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [binomialHamiltonianDensity_def, binomialWeight_def, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    norm_num
  rw [binomialHamiltonian_def]
  exact intervalIntegral.integral_pos (by positivity) hcont.continuousOn hnonneg hpos

end Papers.arxiv_2304_04500
