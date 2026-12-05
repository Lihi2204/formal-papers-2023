module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum.Prime

/-!
# Symbolic Recurrence for Dice-Hitting Generating Functions (`arXiv:2302.00143v1`)

Formalization of the symbolic-computational recurrence (`GFpG`) from Section "Using Symbolic
Computation to Model the Game" and the conditional moments section of Lucy Martinez and Doron
Zeilberger, *"How many Dice Rolls Would It Take to Reach Your Favorite Kind of Number?"*
(compiled TeX title: *"How Many Dice Rolls Would It Take to Hit Your Favorite Kind of Number?"*,
`main.tex`, `arXiv:2302.00143v1`).

## Main declarations

- **Target extraction operator** (`extractTarget`):
  - `extractTarget`, `extractTarget_def`, `coeff_extractTarget`, `extractTarget_zero`,
    `extractTarget_add`, `extractTarget_smul`, `extractTarget_C_mul`, `extractTarget_C`,
    `extractTarget_one`, `extractTarget_X_pow`, `extractTarget_X`, `extractTarget_idempotent`,
    `extractTarget_map`, `extractTarget_neg`, `extractTarget_sub`,
    `eval_one_extractTarget_add_sub`, `extractTarget_example_tex`.
- **Die polynomial and symbolic recurrence** (`diePoly`, `fairDiePoly`, `survivePoly`,
  `inducteePoly`, `truncBivariatePGF`):
  - `diePoly`, `diePoly_def`, `coeff_diePoly`, `eval_diePoly`, `eval_one_diePoly`,
    `diePoly_map`, `coeff_diePoly_mul`, `fairDiePoly`, `fairDiePoly_def`, `coeff_fairDiePoly`,
    `eval_one_fairDiePoly`, `fairDiePoly_map`.
  - `survivePoly`, `inducteePoly`, `truncBivariatePGF` and their zero/successor recurrences,
    ring-homomorphism transfer (`survivePoly_map`, `inducteePoly_map`,
    `truncBivariatePGF_map`), coefficient recurrences (`coeff_inducteePoly_succ`,
    `coeff_survivePoly_succ`), and evaluation identities (`eval_truncBivariatePGF`,
    `eval_one_survivePoly_add_truncBivariatePGF`).
- **Conditional probability generating function, formal partial derivatives, and analytic
  derivative bridge**:
  - `truncExitProb`, `eval_one_survivePoly_add_truncExitProb`, `condTruncPGF`,
    `truncCondDuration`, `truncCondLocation`.
  - `eval_pderiv_zero_truncBivariatePGF`, `eval_pderiv_one_truncBivariatePGF`,
    `eval_one_pderiv_zero_truncBivariatePGF`, `eval_one_pderiv_one_truncBivariatePGF`.
  - `hasDerivAt_eval_truncBivariatePGF_t`, `hasDerivAt_eval_truncBivariatePGF_x`,
    `hasDerivAt_eval_condTruncPGF_t`, `hasDerivAt_eval_condTruncPGF_x`,
    `deriv_eval_condTruncPGF_t_at_one`, `deriv_eval_condTruncPGF_x_at_one`.
- **Worked computations for $R = 1, 2$ over $\mathbb{Q}$**:
  - `inducteePoly_standard_prime_one`, `survivePoly_standard_prime_one`,
    `truncBivariatePGF_standard_prime_one`, `diePoly_mul_survivePoly_standard_prime_one`,
    `inducteePoly_standard_prime_two`, `truncBivariatePGF_standard_prime_two`,
    `survivePoly_standard_prime_two`.
  - `truncExitProb_standard_prime_one`, `truncCondDuration_standard_prime_one`,
    `truncCondLocation_standard_prime_one`, `truncExitProb_standard_prime_two`,
    `truncCondDuration_standard_prime_two`, `truncCondLocation_standard_prime_two`.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), lines 148–266 (bivariate PGF
  $F_R(t, x)$, die PGF $P(x)$, extraction operator $\mathcal{P}$, survival/inductee recurrence for
  $S_R$, $N_R$, $F_R$, worked example `extractTarget_example_tex` at line 182, worked steps
  $R = 1, 2$ at lines 199–231, and procedure `GFpG` at lines 248–266).
- `main.tex` (`arXiv:2302.00143v1`), lines 345–382 (truncated exit
  probability $a_R$, conditional PGF $\overline{F}_R(t, x)$, conditional expected duration $M_R$,
  and conditional expected exiting location $L_R$).

## Formalization Notes

Because `survivePoly` initializes $S_0(x) = x^{\mathrm{init}}$ (`main.tex` line 187),
`truncCondLocation` ($L_R = \partial_x \overline{F}_R(1, 1)$, `main.tex` line 379) computes the
conditional expectation of the absolute exiting location rather than the displacement relative to
`init` mentioned at `main.tex` line 349 when `init > 0`; see `README.md#formalization-notes`
and `Applications.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

open scoped BigOperators

section ExtractTarget

variable {R : Type*} [CommSemiring R]

/-- Target extraction operator $\mathcal{P}$ on polynomials: retains exactly the monomials
$a_i x^i$ with $1 \le i$ and $P(i)$. -/
noncomputable def extractTarget (P : ℕ → Prop) [DecidablePred P] (f : Polynomial R) :
    Polynomial R :=
  ∑ i ∈ f.support with 1 ≤ i ∧ P i, Polynomial.C (f.coeff i) * Polynomial.X ^ i

/-- Definitional unfolding of `extractTarget`. -/
theorem extractTarget_def (P : ℕ → Prop) [DecidablePred P] (f : Polynomial R) :
    extractTarget P f =
      ∑ i ∈ f.support with 1 ≤ i ∧ P i, Polynomial.C (f.coeff i) * Polynomial.X ^ i :=
  rfl

@[simp]
theorem coeff_extractTarget (P : ℕ → Prop) [DecidablePred P] (f : Polynomial R) (k : ℕ) :
    (extractTarget P f).coeff k = if 1 ≤ k ∧ P k then f.coeff k else 0 := by
  simp only [extractTarget_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq]
  by_cases hk : 1 ≤ k ∧ P k <;> by_cases hfk : f.coeff k = 0 <;> simp [hk, hfk]

@[simp]
theorem extractTarget_zero (P : ℕ → Prop) [DecidablePred P] :
    extractTarget P (0 : Polynomial R) = 0 := by
  ext k
  simp

@[simp]
theorem extractTarget_add (P : ℕ → Prop) [DecidablePred P] (f g : Polynomial R) :
    extractTarget P (f + g) = extractTarget P f + extractTarget P g := by
  ext k
  simp only [coeff_extractTarget, Polynomial.coeff_add]
  split_ifs <;> simp

@[simp]
theorem extractTarget_smul {S : Type*} [SMulZeroClass S R] (P : ℕ → Prop) [DecidablePred P]
    (c : S) (f : Polynomial R) :
    extractTarget P (c • f) = c • extractTarget P f := by
  ext k
  simp only [coeff_extractTarget, AddMonoidAlgebra.coeff_smul_apply]
  split_ifs <;> simp

@[simp]
theorem extractTarget_C_mul (P : ℕ → Prop) [DecidablePred P] (c : R) (f : Polynomial R) :
    extractTarget P (Polynomial.C c * f) = Polynomial.C c * extractTarget P f := by
  ext k
  simp only [coeff_extractTarget, Polynomial.coeff_C_mul]
  split_ifs <;> simp

@[simp]
theorem extractTarget_C (P : ℕ → Prop) [DecidablePred P] (a : R) :
    extractTarget P (Polynomial.C a) = 0 := by
  ext k
  simp only [coeff_extractTarget, Polynomial.coeff_C, Polynomial.coeff_zero]
  split_ifs with hk hk0
  · obtain ⟨h1, _⟩ := hk
    omega
  · rfl
  · rfl

@[simp]
theorem extractTarget_one (P : ℕ → Prop) [DecidablePred P] :
    extractTarget P (1 : Polynomial R) = 0 := by
  rw [← Polynomial.C_1, extractTarget_C]

@[simp]
theorem extractTarget_X_pow (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    extractTarget P (Polynomial.X ^ k : Polynomial R) =
      if 1 ≤ k ∧ P k then Polynomial.X ^ k else 0 := by
  ext m
  simp only [coeff_extractTarget, Polynomial.coeff_X_pow]
  by_cases hmk : m = k <;> by_cases hk : 1 ≤ k ∧ P k <;> simp [hmk, hk]

@[simp]
theorem extractTarget_X (P : ℕ → Prop) [DecidablePred P] :
    extractTarget P (Polynomial.X : Polynomial R) = if P 1 then Polynomial.X else 0 := by
  simpa using extractTarget_X_pow (R := R) P 1

/-- `extractTarget P` is idempotent. -/
theorem extractTarget_idempotent (P : ℕ → Prop) [DecidablePred P] (f : Polynomial R) :
    extractTarget P (extractTarget P f) = extractTarget P f := by
  ext k
  simp only [coeff_extractTarget]
  split_ifs <;> rfl

/-- Ring-homomorphism transfer for `extractTarget`. -/
theorem extractTarget_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (P : ℕ → Prop) [DecidablePred P] (f : Polynomial R) :
    (extractTarget P f).map φ = extractTarget P (f.map φ) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_extractTarget]
  split_ifs <;> simp

end ExtractTarget

section ExtractTargetRing

variable {R : Type*} [CommRing R]

@[simp]
theorem extractTarget_neg (P : ℕ → Prop) [DecidablePred P] (f : Polynomial R) :
    extractTarget P (-f) = -extractTarget P f := by
  ext k
  simp only [coeff_extractTarget, Polynomial.coeff_neg]
  split_ifs <;> simp

@[simp]
theorem extractTarget_sub (P : ℕ → Prop) [DecidablePred P] (f g : Polynomial R) :
    extractTarget P (f - g) = extractTarget P f - extractTarget P g := by
  rw [sub_eq_add_neg, extractTarget_add, extractTarget_neg, ← sub_eq_add_neg]

/-- Evaluation at $x = 1$ splits cleanly into the survivor part `f - extractTarget P f` and
the extracted target part `extractTarget P f`. -/
theorem eval_one_extractTarget_add_sub (P : ℕ → Prop) [DecidablePred P] (f : Polynomial R) :
    (f - extractTarget P f).eval 1 + (extractTarget P f).eval 1 = f.eval 1 := by
  rw [← Polynomial.eval_add, sub_add_cancel]

end ExtractTargetRing

/-- Prime-extraction evaluation over $\mathbb{Q}[x]$:
$\mathcal{P}(x + 3 x^2 + 5 x^4 + \frac{1}{2} x^6 + 8 x^7) = 3 x^2 + 8 x^7$. -/
theorem extractTarget_example_tex :
    extractTarget Nat.Prime
        (Polynomial.X + 3 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 4 +
          Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 6 + 8 * Polynomial.X ^ 7) =
      3 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 7 := by
  rw [← Polynomial.C_ofNat 3, ← Polynomial.C_ofNat 5, ← Polynomial.C_ofNat 8]
  simp only [extractTarget_add, extractTarget_X, extractTarget_C_mul, extractTarget_X_pow]
  have h1 : ¬ Nat.Prime 1 := by norm_num
  have h2 : Nat.Prime 2 := by norm_num
  have h4 : ¬ Nat.Prime 4 := by norm_num
  have h6 : ¬ Nat.Prime 6 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  simp [h1, h2, h4, h6, h7]

section DiePoly

variable {R : Type*} [CommSemiring R]

/-- Probability generating polynomial $P(x) = \sum_{i=1}^n w_i x^i$ of an $n$-sided die with
face weights `w`. -/
noncomputable def diePoly (n : ℕ) (w : ℕ → R) : Polynomial R :=
  ∑ i ∈ Finset.Icc 1 n, Polynomial.C (w i) * Polynomial.X ^ i

/-- Definitional unfolding of `diePoly`. -/
theorem diePoly_def (n : ℕ) (w : ℕ → R) :
    diePoly n w = ∑ i ∈ Finset.Icc 1 n, Polynomial.C (w i) * Polynomial.X ^ i :=
  rfl

@[simp]
theorem coeff_diePoly (n : ℕ) (w : ℕ → R) (k : ℕ) :
    (diePoly n w).coeff k = if 1 ≤ k ∧ k ≤ n then w k else 0 := by
  rw [diePoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- Evaluation of `diePoly n w` at `x`. -/
theorem eval_diePoly (n : ℕ) (w : ℕ → R) (x : R) :
    (diePoly n w).eval x = ∑ i ∈ Finset.Icc 1 n, w i * x ^ i := by
  rw [diePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

@[simp]
theorem eval_one_diePoly (n : ℕ) (w : ℕ → R) :
    (diePoly n w).eval 1 = ∑ i ∈ Finset.Icc 1 n, w i := by
  simp [eval_diePoly]

/-- Ring-homomorphism transfer for `diePoly`. -/
theorem diePoly_map {S : Type*} [CommSemiring S] (φ : R →+* S) (n : ℕ) (w : ℕ → R) :
    (diePoly n w).map φ = diePoly n (φ ∘ w) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_diePoly, Function.comp_apply]
  split_ifs <;> simp

/-- Convolution formula for the $k$-th coefficient of `diePoly n w * f`. -/
theorem coeff_diePoly_mul (n : ℕ) (w : ℕ → R) (f : Polynomial R) (k : ℕ) :
    (diePoly n w * f).coeff k = ∑ i ∈ Finset.Icc 1 (min n k), w i * f.coeff (k - i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.Icc 1 (min n k) ⊆ Finset.range (k + 1) := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range, le_min_iff] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc, le_min_iff] at hi
    simp [coeff_diePoly, hi.1, hi.2.1]
  · intro i hi hni
    simp only [Finset.mem_range, Finset.mem_Icc, le_min_iff] at hi hni
    have hnot : ¬ (1 ≤ i ∧ i ≤ n) := fun h ↦ hni ⟨h.1, h.2, Nat.lt_succ_iff.mp hi⟩
    simp [coeff_diePoly, hnot]

/-- Fair $n$-sided die polynomial $P(x) = \frac{1}{n} \sum_{i=1}^n x^i$. -/
noncomputable def fairDiePoly {K : Type*} [Semifield K] (n : ℕ) : Polynomial K :=
  diePoly n (fun _ ↦ (n : K)⁻¹)

/-- Definitional unfolding of `fairDiePoly`. -/
theorem fairDiePoly_def {K : Type*} [Semifield K] (n : ℕ) :
    fairDiePoly (K := K) n = diePoly n (fun _ ↦ (n : K)⁻¹) :=
  rfl

@[simp]
theorem coeff_fairDiePoly {K : Type*} [Semifield K] (n k : ℕ) :
    (fairDiePoly (K := K) n).coeff k = if 1 ≤ k ∧ k ≤ n then (n : K)⁻¹ else 0 :=
  coeff_diePoly n (fun _ ↦ (n : K)⁻¹) k

/-- For `n` invertible in `K`, the fair $n$-sided die polynomial sums to $1$ at $x = 1$. -/
theorem eval_one_fairDiePoly {K : Type*} [Semifield K] {n : ℕ} (hn : (n : K) ≠ 0) :
    (fairDiePoly (K := K) n).eval 1 = 1 := by
  rw [fairDiePoly_def, eval_one_diePoly, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_inv_cancel₀ hn]

/-- Ring-homomorphism transfer for `fairDiePoly`. -/
theorem fairDiePoly_map {K L : Type*} [Semifield K] [Semifield L] (φ : K →+* L) (n : ℕ) :
    (fairDiePoly (K := K) n).map φ = fairDiePoly (K := L) n := by
  rw [fairDiePoly_def, fairDiePoly_def, diePoly_map]
  congr 1
  ext i
  simp

end DiePoly

section SymbolicRecurrence

variable {R : Type*} [CommRing R]

/-- Survival polynomial $S_r(x)$ after $r$ rounds, starting from $x^{\mathrm{init}}$ and
filtering out target values satisfying $P$. -/
noncomputable def survivePoly (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] : ℕ → Polynomial R
  | 0 => Polynomial.X ^ init
  | r + 1 =>
    let s := survivePoly n w init P r
    diePoly n w * s - extractTarget P (diePoly n w * s)

/-- Inductee polynomial $N_r(x)$ for hits occurring on round $r$. -/
noncomputable def inducteePoly (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] : ℕ → Polynomial R
  | 0 => 0
  | r + 1 => extractTarget P (diePoly n w * survivePoly n w init P r)

/-- Truncated bivariate probability generating function $F_r(t, x) \in R[t, x]$, where
`MvPolynomial.X 0` represents $t$ and `MvPolynomial.X 1` represents $x$. -/
noncomputable def truncBivariatePGF (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] : ℕ → MvPolynomial (Fin 2) R
  | 0 => 0
  | r + 1 =>
    truncBivariatePGF n w init P r +
      Polynomial.aeval (MvPolynomial.X 1) (inducteePoly n w init P (r + 1)) *
        MvPolynomial.X 0 ^ (r + 1)

@[simp]
theorem survivePoly_zero (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    survivePoly n w init P 0 = Polynomial.X ^ init :=
  rfl

/-- Successor recurrence for `survivePoly`. -/
theorem survivePoly_succ (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) :
    survivePoly n w init P (r + 1) =
      diePoly n w * survivePoly n w init P r - inducteePoly n w init P (r + 1) :=
  rfl

@[simp]
theorem inducteePoly_zero (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    inducteePoly n w init P 0 = 0 :=
  rfl

/-- Successor recurrence for `inducteePoly`. -/
theorem inducteePoly_succ (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) :
    inducteePoly n w init P (r + 1) =
      extractTarget P (diePoly n w * survivePoly n w init P r) :=
  rfl

@[simp]
theorem truncBivariatePGF_zero (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    truncBivariatePGF n w init P 0 = 0 :=
  rfl

/-- Successor recurrence for `truncBivariatePGF`. -/
theorem truncBivariatePGF_succ (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncBivariatePGF n w init P (r + 1) =
      truncBivariatePGF n w init P r +
        Polynomial.aeval (MvPolynomial.X 1) (inducteePoly n w init P (r + 1)) *
          MvPolynomial.X 0 ^ (r + 1) :=
  rfl

/-- Ring-homomorphism transfer for `survivePoly`. -/
theorem survivePoly_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (w : ℕ → R)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    (survivePoly n w init P r).map φ = survivePoly n (φ ∘ w) init P r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [survivePoly_succ, inducteePoly_succ, Polynomial.map_sub, Polynomial.map_mul,
      diePoly_map, ih, extractTarget_map, Polynomial.map_mul, diePoly_map, ih,
      ← inducteePoly_succ, ← survivePoly_succ]

/-- Ring-homomorphism transfer for `inducteePoly`. -/
theorem inducteePoly_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (w : ℕ → R)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    (inducteePoly n w init P r).map φ = inducteePoly n (φ ∘ w) init P r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [inducteePoly_succ, inducteePoly_succ, extractTarget_map, Polynomial.map_mul,
      diePoly_map, survivePoly_map]

private theorem mvPolynomial_map_aeval_X {S : Type*} [CommRing S] (φ : R →+* S)
    (i : Fin 2) (p : Polynomial R) :
    MvPolynomial.map φ (Polynomial.aeval (MvPolynomial.X i) p) =
      Polynomial.aeval (MvPolynomial.X i) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

/-- Ring-homomorphism transfer for `truncBivariatePGF`. -/
theorem truncBivariatePGF_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (w : ℕ → R)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    MvPolynomial.map φ (truncBivariatePGF n w init P r) =
      truncBivariatePGF n (φ ∘ w) init P r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [truncBivariatePGF_succ, truncBivariatePGF_succ, map_add, map_mul, map_pow,
      MvPolynomial.map_X, ih, mvPolynomial_map_aeval_X, inducteePoly_map]

/-- Coefficient recurrence for `inducteePoly` at round `r + 1`. -/
theorem coeff_inducteePoly_succ (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r k : ℕ) :
    (inducteePoly n w init P (r + 1)).coeff k =
      if 1 ≤ k ∧ P k then
        ∑ i ∈ Finset.Icc 1 (min n k), w i * (survivePoly n w init P r).coeff (k - i)
      else 0 := by
  rw [inducteePoly_succ, coeff_extractTarget, coeff_diePoly_mul]

/-- Coefficient recurrence for `survivePoly` at round `r + 1`. -/
theorem coeff_survivePoly_succ (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r k : ℕ) :
    (survivePoly n w init P (r + 1)).coeff k =
      if 1 ≤ k ∧ P k then 0
      else ∑ i ∈ Finset.Icc 1 (min n k), w i * (survivePoly n w init P r).coeff (k - i) := by
  rw [survivePoly_succ, inducteePoly_succ, Polynomial.coeff_sub, coeff_extractTarget,
    coeff_diePoly_mul]
  split_ifs <;> simp

/-- Closed sum representation of `truncBivariatePGF`. -/
theorem truncBivariatePGF_eq_sum (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncBivariatePGF n w init P r =
      ∑ k ∈ Finset.Icc 1 r,
        Polynomial.aeval (MvPolynomial.X 1) (inducteePoly n w init P k) *
          MvPolynomial.X 0 ^ k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [truncBivariatePGF_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos r)]

private theorem eval_mvPolynomial_aeval_X (v : Fin 2 → R) (i : Fin 2) (p : Polynomial R) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X i) p) = p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

/-- Evaluation of `truncBivariatePGF` at `v : Fin 2 → R` expands as the finite sum over
rounds $1 \le k \le r$. -/
theorem eval_truncBivariatePGF (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v (truncBivariatePGF n w init P r) =
      ∑ k ∈ Finset.Icc 1 r, (inducteePoly n w init P k).eval (v 1) * v 0 ^ k := by
  rw [truncBivariatePGF_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, MvPolynomial.eval_X, eval_mvPolynomial_aeval_X]

/-- Total probability conservation at $x = 1, t = 1$ when the die weights sum to $1$. -/
theorem eval_one_survivePoly_add_truncBivariatePGF (n : ℕ) (w : ℕ → R) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hw : (diePoly n w).eval 1 = 1) (r : ℕ) :
    (survivePoly n w init P r).eval 1 +
        MvPolynomial.eval (fun _ ↦ 1) (truncBivariatePGF n w init P r) =
      1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [survivePoly_succ, inducteePoly_succ, truncBivariatePGF_succ, map_add, map_mul,
      map_pow, MvPolynomial.eval_X, one_pow, mul_one, eval_mvPolynomial_aeval_X,
      inducteePoly_succ, ← add_assoc, add_right_comm _ (MvPolynomial.eval _ _),
      eval_one_extractTarget_add_sub, Polynomial.eval_mul, hw, one_mul, ih]

end SymbolicRecurrence

section ConditionalAndDeriv

section Ring

variable {R : Type*} [CommRing R]

/-- Truncated exit probability $a_R = F_R(1, 1)$ of hitting $P$ in at most $r$ rounds. -/
noncomputable def truncExitProb (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : R :=
  MvPolynomial.eval (fun _ ↦ 1) (truncBivariatePGF n w init P r)

/-- Definitional unfolding of `truncExitProb`. -/
theorem truncExitProb_def (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) :
    truncExitProb n w init P r =
      MvPolynomial.eval (fun _ ↦ 1) (truncBivariatePGF n w init P r) :=
  rfl

@[simp]
theorem truncExitProb_zero (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    truncExitProb n w init P 0 = 0 := by
  simp [truncExitProb_def]

/-- Successor formula for `truncExitProb`. -/
theorem truncExitProb_succ (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) :
    truncExitProb n w init P (r + 1) =
      truncExitProb n w init P r + (inducteePoly n w init P (r + 1)).eval 1 := by
  rw [truncExitProb_def, truncBivariatePGF_succ, map_add, map_mul, map_pow,
    MvPolynomial.eval_X, one_pow, mul_one, eval_mvPolynomial_aeval_X, truncExitProb_def]

/-- Sum formula $a_r = \sum_{k=1}^r N_k(1)$ for `truncExitProb`. -/
theorem truncExitProb_eq_sum (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncExitProb n w init P r = ∑ k ∈ Finset.Icc 1 r, (inducteePoly n w init P k).eval 1 := by
  rw [truncExitProb_def, eval_truncBivariatePGF]
  simp

/-- Ring-homomorphism transfer for `truncExitProb`. -/
theorem truncExitProb_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (w : ℕ → R)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncExitProb n w init P r) = truncExitProb n (φ ∘ w) init P r := by
  rw [truncExitProb_eq_sum, truncExitProb_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← inducteePoly_map, ← Polynomial.eval_map_apply, map_one]

/-- Survival probability plus truncated exit probability equals $1$ when the die weights sum
to $1$. -/
theorem eval_one_survivePoly_add_truncExitProb (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hw : (diePoly n w).eval 1 = 1) (r : ℕ) :
    (survivePoly n w init P r).eval 1 + truncExitProb n w init P r = 1 :=
  eval_one_survivePoly_add_truncBivariatePGF n w init P hw r

private theorem pderiv_zero_aeval_X_one (p : Polynomial R) :
    MvPolynomial.pderiv (0 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) p) =
      0 := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, MvPolynomial.pderiv_mul, ih,
      zero_mul, zero_add, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]

private theorem pderiv_one_aeval_X_one (p : Polynomial R) :
    MvPolynomial.pderiv (1 : Fin 2)
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) p) =
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) p.derivative := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, MvPolynomial.pderiv_mul, ih,
      MvPolynomial.pderiv_X_self, mul_one]
    conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add,
      map_mul, Polynomial.aeval_X]

/-- Formal partial derivative of `truncBivariatePGF` with respect to `t` (`MvPolynomial.X 0`),
evaluated at `v : Fin 2 → R`. -/
theorem eval_pderiv_zero_truncBivariatePGF (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r)) =
      ∑ k ∈ Finset.Icc 1 r, (k : R) * (inducteePoly n w init P k).eval (v 1) * v 0 ^ (k - 1) := by
  rw [truncBivariatePGF_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, pderiv_zero_aeval_X_one, zero_mul, zero_add,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, map_mul, map_mul,
    eval_mvPolynomial_aeval_X, map_natCast, map_pow, MvPolynomial.eval_X]
  ring

/-- Formal partial derivative of `truncBivariatePGF` with respect to `t` (`MvPolynomial.X 0`),
evaluated at `(t, x) = (1, 1)`. -/
theorem eval_one_pderiv_zero_truncBivariatePGF (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r)) =
      ∑ k ∈ Finset.Icc 1 r, (k : R) * (inducteePoly n w init P k).eval 1 := by
  rw [eval_pderiv_zero_truncBivariatePGF]
  simp

/-- Formal partial derivative of `truncBivariatePGF` with respect to `x` (`MvPolynomial.X 1`),
evaluated at `v : Fin 2 → R`. -/
theorem eval_pderiv_one_truncBivariatePGF (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) (v : Fin 2 → R) :
    MvPolynomial.eval v (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)) =
      ∑ k ∈ Finset.Icc 1 r, (inducteePoly n w init P k).derivative.eval (v 1) * v 0 ^ k := by
  rw [truncBivariatePGF_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h10 : MvPolynomial.pderiv (1 : Fin 2) ((MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) R) ^ k) = 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero]
  rw [MvPolynomial.pderiv_mul, pderiv_one_aeval_X_one, h10, mul_zero, add_zero, map_mul,
    map_pow, MvPolynomial.eval_X, eval_mvPolynomial_aeval_X]

/-- Formal partial derivative of `truncBivariatePGF` with respect to `x` (`MvPolynomial.X 1`),
evaluated at `(t, x) = (1, 1)`. -/
theorem eval_one_pderiv_one_truncBivariatePGF (n : ℕ) (w : ℕ → R) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)) =
      ∑ k ∈ Finset.Icc 1 r, (inducteePoly n w init P k).derivative.eval 1 := by
  rw [eval_pderiv_one_truncBivariatePGF]
  simp

end Ring

section Field

variable {K : Type*} [Field K]

/-- Conditional probability generating function $\overline{F}_r(t, x) = F_r(t, x) / a_r$,
conditioned on hitting $P$ in at most $r$ rounds. -/
noncomputable def condTruncPGF (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C (truncExitProb n w init P r)⁻¹ * truncBivariatePGF n w init P r

/-- Definitional unfolding of `condTruncPGF`. -/
theorem condTruncPGF_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) :
    condTruncPGF n w init P r =
      MvPolynomial.C (truncExitProb n w init P r)⁻¹ * truncBivariatePGF n w init P r :=
  rfl

/-- When the exit probability $a_r$ is nonzero, $\overline{F}_r(1, 1) = 1$. -/
theorem eval_one_condTruncPGF (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) (ha : truncExitProb n w init P r ≠ 0) :
    MvPolynomial.eval (fun _ ↦ 1) (condTruncPGF n w init P r) = 1 := by
  rw [condTruncPGF_def, map_mul, MvPolynomial.eval_C, ← truncExitProb_def,
    inv_mul_cancel₀ ha]

/-- Field-homomorphism transfer for `condTruncPGF`. -/
theorem condTruncPGF_map {L : Type*} [Field L] (φ : K →+* L) (n : ℕ) (w : ℕ → K)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    MvPolynomial.map φ (condTruncPGF n w init P r) = condTruncPGF n (φ ∘ w) init P r := by
  rw [condTruncPGF_def, condTruncPGF_def, map_mul, MvPolynomial.map_C, map_inv₀,
    truncExitProb_map, truncBivariatePGF_map]

/-- Conditional expected duration $M_r = \frac{\partial}{\partial t} \overline{F}_r(1, 1)$
given termination within $r$ rounds. -/
noncomputable def truncCondDuration (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 0 (condTruncPGF n w init P r))

/-- Definitional unfolding of `truncCondDuration`. -/
theorem truncCondDuration_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDuration n w init P r =
      MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 0 (condTruncPGF n w init P r)) :=
  rfl

/-- Quotient formula $M_r = \frac{\partial}{\partial t} F_r(1, 1) / a_r$. -/
theorem truncCondDuration_eq_div (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDuration n w init P r =
      MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r)) /
        truncExitProb n w init P r := by
  rw [truncCondDuration_def, condTruncPGF_def, MvPolynomial.pderiv_C_mul, map_mul,
    MvPolynomial.eval_C, inv_mul_eq_div]

/-- Sum formula $M_r = \left(\sum_{k=1}^r k N_k(1)\right) / a_r$. -/
theorem truncCondDuration_eq_sum_div (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondDuration n w init P r =
      (∑ k ∈ Finset.Icc 1 r, (k : K) * (inducteePoly n w init P k).eval 1) /
        truncExitProb n w init P r := by
  rw [truncCondDuration_eq_div, eval_one_pderiv_zero_truncBivariatePGF]

/-- Field-homomorphism transfer for `truncCondDuration`. -/
theorem truncCondDuration_map {L : Type*} [Field L] (φ : K →+* L) (n : ℕ) (w : ℕ → K)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondDuration n w init P r) = truncCondDuration n (φ ∘ w) init P r := by
  rw [truncCondDuration_eq_sum_div, truncCondDuration_eq_sum_div, map_div₀, map_sum,
    truncExitProb_map]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_natCast, ← inducteePoly_map, ← Polynomial.eval_map_apply, map_one]

/-- Conditional expected exiting location
$L_r = \frac{\partial}{\partial x} \overline{F}_r(1, 1)$ given termination within $r$ rounds. -/
noncomputable def truncCondLocation (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) : K :=
  MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 1 (condTruncPGF n w init P r))

/-- Definitional unfolding of `truncCondLocation`. -/
theorem truncCondLocation_def (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocation n w init P r =
      MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 1 (condTruncPGF n w init P r)) :=
  rfl

/-- Quotient formula $L_r = \frac{\partial}{\partial x} F_r(1, 1) / a_r$. -/
theorem truncCondLocation_eq_div (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocation n w init P r =
      MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)) /
        truncExitProb n w init P r := by
  rw [truncCondLocation_def, condTruncPGF_def, MvPolynomial.pderiv_C_mul, map_mul,
    MvPolynomial.eval_C, inv_mul_eq_div]

/-- Sum formula $L_r = \left(\sum_{k=1}^r N_k'(1)\right) / a_r$. -/
theorem truncCondLocation_eq_sum_div (n : ℕ) (w : ℕ → K) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    truncCondLocation n w init P r =
      (∑ k ∈ Finset.Icc 1 r, (inducteePoly n w init P k).derivative.eval 1) /
        truncExitProb n w init P r := by
  rw [truncCondLocation_eq_div, eval_one_pderiv_one_truncBivariatePGF]

/-- Field-homomorphism transfer for `truncCondLocation`. -/
theorem truncCondLocation_map {L : Type*} [Field L] (φ : K →+* L) (n : ℕ) (w : ℕ → K)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    φ (truncCondLocation n w init P r) = truncCondLocation n (φ ∘ w) init P r := by
  rw [truncCondLocation_eq_sum_div, truncCondLocation_eq_sum_div, map_div₀, map_sum,
    truncExitProb_map]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← inducteePoly_map, Polynomial.derivative_map, ← Polynomial.eval_map_apply, map_one]

end Field

section AnalyticBridge

private theorem vec_one_one_eq_const : (![(1 : ℝ), 1] : Fin 2 → ℝ) = fun _ ↦ 1 := by
  ext i
  fin_cases i <;> rfl

/-- Analytic derivative bridge in the first variable $t$ (`MvPolynomial.X 0`) for any
bivariate polynomial $F \in \mathbb{R}[t, x]$. -/
theorem hasDerivAt_eval_mvPolynomial_zero (F : MvPolynomial (Fin 2) ℝ) (t₀ x₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![t, x₀] F)
      (MvPolynomial.eval ![t₀, x₀] (MvPolynomial.pderiv 0 F)) t₀ := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const t₀ a
  | add p q hp hq =>
    simpa [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · convert hp.fun_mul (hasDerivAt_id t₀) using 1
      · simp
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        simp
    · convert hp.mul_const x₀ using 1
      · simp
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide)]
        simp

/-- Analytic derivative bridge in the second variable $x$ (`MvPolynomial.X 1`) for any
bivariate polynomial $F \in \mathbb{R}[t, x]$. -/
theorem hasDerivAt_eval_mvPolynomial_one (F : MvPolynomial (Fin 2) ℝ) (t₀ x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ MvPolynomial.eval ![t₀, x] F)
      (MvPolynomial.eval ![t₀, x₀] (MvPolynomial.pderiv 1 F)) x₀ := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const x₀ a
  | add p q hp hq =>
    simpa [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · convert hp.mul_const t₀ using 1
      · simp
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide)]
        simp
    · convert hp.fun_mul (hasDerivAt_id x₀) using 1
      · simp
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        simp

/-- Analytic `HasDerivAt` bridge in $t$ for `truncBivariatePGF` over $\mathbb{R}$. -/
theorem hasDerivAt_eval_truncBivariatePGF_t (n : ℕ) (w : ℕ → ℝ) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (t₀ x₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![t, x₀] (truncBivariatePGF n w init P r))
      (MvPolynomial.eval ![t₀, x₀] (MvPolynomial.pderiv 0 (truncBivariatePGF n w init P r)))
      t₀ :=
  hasDerivAt_eval_mvPolynomial_zero (truncBivariatePGF n w init P r) t₀ x₀

/-- Analytic `HasDerivAt` bridge in $x$ for `truncBivariatePGF` over $\mathbb{R}$. -/
theorem hasDerivAt_eval_truncBivariatePGF_x (n : ℕ) (w : ℕ → ℝ) (init : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (t₀ x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ MvPolynomial.eval ![t₀, x] (truncBivariatePGF n w init P r))
      (MvPolynomial.eval ![t₀, x₀] (MvPolynomial.pderiv 1 (truncBivariatePGF n w init P r)))
      x₀ :=
  hasDerivAt_eval_mvPolynomial_one (truncBivariatePGF n w init P r) t₀ x₀

/-- Analytic `HasDerivAt` identity at $(1, 1)$ matching `truncCondDuration` ($M_r$) over
$\mathbb{R}$. -/
theorem hasDerivAt_eval_condTruncPGF_t (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![t, 1] (condTruncPGF n w init P r))
      (truncCondDuration n w init P r) 1 := by
  simpa [truncCondDuration_def, vec_one_one_eq_const] using
    hasDerivAt_eval_mvPolynomial_zero (condTruncPGF n w init P r) 1 1

/-- Analytic `HasDerivAt` identity at $(1, 1)$ matching `truncCondLocation` ($L_r$) over
$\mathbb{R}$. -/
theorem hasDerivAt_eval_condTruncPGF_x (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    HasDerivAt (fun x : ℝ ↦ MvPolynomial.eval ![1, x] (condTruncPGF n w init P r))
      (truncCondLocation n w init P r) 1 := by
  simpa [truncCondLocation_def, vec_one_one_eq_const] using
    hasDerivAt_eval_mvPolynomial_one (condTruncPGF n w init P r) 1 1

/-- Analytic derivative $M_r = \frac{d}{dt}\big|_{t=1} \overline{F}_r(t, 1)$ over $\mathbb{R}$. -/
theorem deriv_eval_condTruncPGF_t_at_one (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    deriv (fun t : ℝ ↦ MvPolynomial.eval ![t, 1] (condTruncPGF n w init P r)) 1 =
      truncCondDuration n w init P r :=
  (hasDerivAt_eval_condTruncPGF_t n w init P r).deriv

/-- Analytic derivative $L_r = \frac{d}{dx}\big|_{x=1} \overline{F}_r(1, x)$ over $\mathbb{R}$. -/
theorem deriv_eval_condTruncPGF_x_at_one (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (r : ℕ) :
    deriv (fun x : ℝ ↦ MvPolynomial.eval ![1, x] (condTruncPGF n w init P r)) 1 =
      truncCondLocation n w init P r :=
  (hasDerivAt_eval_condTruncPGF_x n w init P r).deriv

end AnalyticBridge

end ConditionalAndDeriv

section WorkedExamples

private theorem diePoly_standard_six :
    diePoly 6 (fun _ ↦ (1 / 6 : ℚ)) =
      Polynomial.C (1 / 6) * Polynomial.X + Polynomial.C (1 / 6) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 6) * Polynomial.X ^ 3 + Polynomial.C (1 / 6) * Polynomial.X ^ 4 +
        Polynomial.C (1 / 6) * Polynomial.X ^ 5 + Polynomial.C (1 / 6) * Polynomial.X ^ 6 := by
  rw [diePoly_def, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
  simp [add_assoc]

/-- Worked computation for $N_1(x)$ with a fair $6$-sided die starting at $0$ targeting primes. -/
theorem inducteePoly_standard_prime_one :
    inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 =
      Polynomial.C (1 / 6) * Polynomial.X ^ 2 + Polynomial.C (1 / 6) * Polynomial.X ^ 3 +
        Polynomial.C (1 / 6) * Polynomial.X ^ 5 := by
  rw [inducteePoly_succ, survivePoly_zero, pow_zero, mul_one, diePoly_standard_six]
  simp only [extractTarget_add, extractTarget_C_mul, extractTarget_X, extractTarget_X_pow]
  have hp : ¬ Nat.Prime 1 ∧ Nat.Prime 2 ∧ Nat.Prime 3 ∧ ¬ Nat.Prime 4 ∧ Nat.Prime 5 ∧
      ¬ Nat.Prime 6 := by norm_num
  simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, add_assoc]

/-- Worked computation for $S_1(x)$ with a fair $6$-sided die starting at $0$ targeting primes. -/
theorem survivePoly_standard_prime_one :
    survivePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 =
      Polynomial.C (1 / 6) * Polynomial.X + Polynomial.C (1 / 6) * Polynomial.X ^ 4 +
        Polynomial.C (1 / 6) * Polynomial.X ^ 6 := by
  rw [survivePoly_succ, survivePoly_zero, pow_zero, mul_one, diePoly_standard_six,
    inducteePoly_standard_prime_one]
  ring

/-- Worked computation for $F_1(t, x)$ with a fair $6$-sided die starting at $0$ targeting
primes. -/
theorem truncBivariatePGF_standard_prime_one :
    truncBivariatePGF 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 =
      (MvPolynomial.C (1 / 6) * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C (1 / 6) * MvPolynomial.X 1 ^ 3 +
          MvPolynomial.C (1 / 6) * MvPolynomial.X 1 ^ 5) *
        MvPolynomial.X 0 := by
  rw [truncBivariatePGF_succ, truncBivariatePGF_zero, zero_add, pow_one,
    inducteePoly_standard_prime_one]
  simp

/-- Worked computation for $P(x) S_1(x)$ with a fair $6$-sided die starting at $0$ targeting
primes. -/
theorem diePoly_mul_survivePoly_standard_prime_one :
    diePoly 6 (fun _ ↦ (1 / 6 : ℚ)) * survivePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 =
      Polynomial.C (1 / 36) * Polynomial.X ^ 2 + Polynomial.C (1 / 36) * Polynomial.X ^ 3 +
        Polynomial.C (1 / 36) * Polynomial.X ^ 4 + Polynomial.C (1 / 18) * Polynomial.X ^ 5 +
        Polynomial.C (1 / 18) * Polynomial.X ^ 6 + Polynomial.C (1 / 12) * Polynomial.X ^ 7 +
        Polynomial.C (1 / 18) * Polynomial.X ^ 8 + Polynomial.C (1 / 18) * Polynomial.X ^ 9 +
        Polynomial.C (1 / 18) * Polynomial.X ^ 10 + Polynomial.C (1 / 36) * Polynomial.X ^ 11 +
        Polynomial.C (1 / 36) * Polynomial.X ^ 12 := by
  have h18 : Polynomial.C (1 / 18 : ℚ) = Polynomial.C (1 / 36) + Polynomial.C (1 / 36) := by
    rw [← Polynomial.C_add]; norm_num
  have h12 : Polynomial.C (1 / 12 : ℚ) =
      Polynomial.C (1 / 36) + Polynomial.C (1 / 36) + Polynomial.C (1 / 36) := by
    rw [← Polynomial.C_add, ← Polynomial.C_add]; norm_num
  have h36 : Polynomial.C (1 / 6 : ℚ) * Polynomial.C (1 / 6) = Polynomial.C (1 / 36) := by
    rw [← Polynomial.C_mul]; norm_num
  rw [diePoly_standard_six, survivePoly_standard_prime_one, h18, h12]
  simp only [add_mul, mul_add]
  simp only [mul_assoc, mul_left_comm (Polynomial.X ^ _), mul_left_comm Polynomial.X]
  simp only [← mul_assoc (Polynomial.C (1 / 6 : ℚ)), h36]
  ring

/-- Worked computation for $N_2(x)$ with a fair $6$-sided die starting at $0$ targeting primes. -/
theorem inducteePoly_standard_prime_two :
    inducteePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 =
      Polynomial.C (1 / 36) * Polynomial.X ^ 2 + Polynomial.C (1 / 36) * Polynomial.X ^ 3 +
        Polynomial.C (1 / 18) * Polynomial.X ^ 5 + Polynomial.C (1 / 12) * Polynomial.X ^ 7 +
        Polynomial.C (1 / 36) * Polynomial.X ^ 11 := by
  rw [inducteePoly_succ, diePoly_mul_survivePoly_standard_prime_one]
  simp only [extractTarget_add, extractTarget_C_mul, extractTarget_X_pow]
  rcases (by norm_num : Nat.Prime 2 ∧ Nat.Prime 3 ∧ ¬ Nat.Prime 4 ∧ Nat.Prime 5 ∧
      ¬ Nat.Prime 6 ∧ Nat.Prime 7 ∧ ¬ Nat.Prime 8 ∧ ¬ Nat.Prime 9 ∧ ¬ Nat.Prime 10 ∧
      Nat.Prime 11 ∧ ¬ Nat.Prime 12) with
    ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  simp [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, add_assoc]

/-- Worked computation for $F_2(t, x)$ with a fair $6$-sided die starting at $0$ targeting
primes. -/
theorem truncBivariatePGF_standard_prime_two :
    truncBivariatePGF 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 =
      (MvPolynomial.C (1 / 6) * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C (1 / 6) * MvPolynomial.X 1 ^ 3 +
          MvPolynomial.C (1 / 6) * MvPolynomial.X 1 ^ 5) *
        MvPolynomial.X 0 +
      (MvPolynomial.C (1 / 36) * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C (1 / 36) * MvPolynomial.X 1 ^ 3 +
          MvPolynomial.C (1 / 18) * MvPolynomial.X 1 ^ 5 +
          MvPolynomial.C (1 / 12) * MvPolynomial.X 1 ^ 7 +
          MvPolynomial.C (1 / 36) * MvPolynomial.X 1 ^ 11) *
        MvPolynomial.X 0 ^ 2 := by
  rw [truncBivariatePGF_succ, truncBivariatePGF_standard_prime_one, inducteePoly_standard_prime_two]
  simp

/-- Worked computation for $S_2(x)$ with a fair $6$-sided die starting at $0$ targeting primes. -/
theorem survivePoly_standard_prime_two :
    survivePoly 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 =
      Polynomial.C (1 / 36) * Polynomial.X ^ 4 + Polynomial.C (1 / 18) * Polynomial.X ^ 6 +
        Polynomial.C (1 / 18) * Polynomial.X ^ 8 + Polynomial.C (1 / 18) * Polynomial.X ^ 9 +
        Polynomial.C (1 / 18) * Polynomial.X ^ 10 + Polynomial.C (1 / 36) * Polynomial.X ^ 12 := by
  rw [survivePoly_succ, diePoly_mul_survivePoly_standard_prime_one,
    inducteePoly_standard_prime_two]
  ring

/-- Exact exit probability $a_1 = 1/2$ for hitting a prime in at most $1$ roll of a fair
$6$-sided die starting at $0$. -/
theorem truncExitProb_standard_prime_one :
    truncExitProb 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 1 / 2 := by
  rw [truncExitProb_eq_sum, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton,
    inducteePoly_standard_prime_one]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  norm_num

/-- Exact conditional expected duration $M_1 = 1$ given termination in at most $1$ roll. -/
theorem truncCondDuration_standard_prime_one :
    truncCondDuration 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 1 := by
  rw [truncCondDuration_eq_sum_div, truncExitProb_standard_prime_one,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, inducteePoly_standard_prime_one]
  simp only [Nat.cast_one, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  norm_num

/-- Exact conditional expected exiting location $L_1 = 10/3$ given termination in at most $1$
roll. -/
theorem truncCondLocation_standard_prime_one :
    truncCondLocation 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 1 = 10 / 3 := by
  rw [truncCondLocation_eq_sum_div, truncExitProb_standard_prime_one,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, inducteePoly_standard_prime_one]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    mul_one]
  norm_num

/-- Exact exit probability $a_2 = 13/18$ for hitting a prime in at most $2$ rolls of a fair
$6$-sided die starting at $0$. -/
theorem truncExitProb_standard_prime_two :
    truncExitProb 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 13 / 18 := by
  rw [truncExitProb_eq_sum, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), inducteePoly_standard_prime_one,
    inducteePoly_standard_prime_two]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  norm_num

/-- Exact conditional expected duration $M_2 = 17/13$ given termination in at most $2$ rolls. -/
theorem truncCondDuration_standard_prime_two :
    truncCondDuration 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 17 / 13 := by
  rw [truncCondDuration_eq_sum_div, truncExitProb_standard_prime_two,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    inducteePoly_standard_prime_one, inducteePoly_standard_prime_two]
  simp only [Nat.cast_one, Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  norm_num

/-- Exact conditional expected exiting location $L_2 = 107/26$ given termination in at most $2$
rolls. -/
theorem truncCondLocation_standard_prime_two :
    truncCondLocation 6 (fun _ ↦ (1 / 6 : ℚ)) 0 Nat.Prime 2 = 107 / 26 := by
  rw [truncCondLocation_eq_sum_div, truncExitProb_standard_prime_two,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    inducteePoly_standard_prime_one, inducteePoly_standard_prime_two]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    mul_one]
  norm_num

end WorkedExamples

end Papers.arxiv_2302_00143
