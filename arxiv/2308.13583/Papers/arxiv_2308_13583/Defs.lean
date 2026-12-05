module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Roberto S. Costas-Santos,
   "Orthogonality of the big $-1$ Jacobi polynomials for non-standard parameters",
   arXiv:2308.13583, https://arxiv.org/abs/2308.13583. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_13583/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.Polynomial
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

/-!
# Definitions and Preliminary Material for Big $-1$ Jacobi Polynomials

This module formalizes Section 2 ("Preliminary material and notations") and the
core definitions of Section 3 ("Big $-1$ Jacobi polynomials") of
Howard S. Cohl and Roberto S. Costas-Santos, *Orthogonality of the big $-1$ Jacobi polynomials
for non-standard parameters* (`arXiv:2308.13583v1`).

## Main Definitions and Results

- `ascPochhammer_eval_eq_gamma_div`: Equation (2.2), relating the ascending
  Pochhammer symbol `(ascPochhammer ℂ n).eval a` to `Complex.Gamma (a + n) / Complex.Gamma a`
  for `a ∉ -ℕ₀`.
- `clearedHypergeometricPoly` / `clearedHypergeometric`: the denominator-cleared terminating Gauss
  hypergeometric polynomial
  $$F_m(b, c; z) = \sum_{k=0}^m \frac{(-m)_k (b)_k}{k!} (c + k)_{m - k} z^k,$$
  together with `clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric` showing
  $$F_m(b, c; z) = (c)_m \, {}_2F_1(-m, b; c; z)$$
  whenever $(c)_m \ne 0$, and `tendsto_ascPochhammer_mul_ordinaryHypergeometric` showing that
  $F_m(b, c; z)$ is the continuous limit of $(c')_m \, {}_2F_1(-m, b; c'; z)$ as $c' \to c$.
- `bigMinusOneJacobiKappa` / `bigMinusOneJacobiKappaPaper`: the normalization constant $\kappa_n$
  of Equation (3.2), both in its monic form (with odd Pochhammer subscript
  $(n+1)/2$) and its verbatim printed form (with $(n-1)/2$).
- `bigMinusOneJacobiPoly` / `bigMinusOneJacobiEval`: the monic big $-1$ Jacobi polynomials
  $Q_n^{(0)}(x; \alpha, \beta, c)$ of Equation (3.1) as elements of `ℂ[X]`
  and evaluated complex functions, together with `bigMinusOneJacobiEval_eq_hypergeometric` matching
  Equation (3.1) in terms of `ordinaryHypergeometric` (`₂F₁`).
- `bigMinusOneJacobiRecB` / `bigMinusOneJacobiRecU`: the three-term recurrence coefficients $b_n$
  and $u_n$ of Equations (3.4)–(3.5), positivity of $u_n$ in the
  standard parameter regime ($\alpha, \beta > -1$, $c \in \mathbb{R} \setminus \{\pm 1\}$), and
  Remark 3.1 on the vanishing of $u_{2N-1}$ (resp. $u_{2N+1}$) at negative odd
  integer parameters $\alpha = -2N+1$ or $\beta = -2N+1$ (resp. $-2N-1$).
-/

public section

namespace Papers.arxiv_2308_13583

open Polynomial Finset Filter Topology
open scoped Nat

/-! ### Section 2: Preliminary Material, Pochhammer Symbols, and Hypergeometric Series -/

/-- Equation (2.2): for any `a : ℂ` not a non-positive integer
(`∀ k < n, a + (k : ℂ) ≠ 0` and `Complex.Gamma a ≠ 0`), the shifted factorial `(a)_n` is given by
the ratio of Gamma functions `Complex.Gamma (a + n) / Complex.Gamma a`. -/
theorem ascPochhammer_eval_eq_gamma_div {a : ℂ} (n : ℕ) (ha : ∀ k < n, a + (k : ℂ) ≠ 0)
    (ha0 : Complex.Gamma a ≠ 0) :
    (ascPochhammer ℂ n).eval a = Complex.Gamma (a + (n : ℂ)) / Complex.Gamma a := by
  induction n with
  | zero =>
    simp [div_self ha0]
  | succ m ih =>
    have hm : a + (m : ℂ) ≠ 0 := ha m (Nat.lt_succ_self m)
    rw [ascPochhammer_succ_eval, ih (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)),
      Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one (a + (m : ℂ)) hm]
    ring

/-- Corollary of Equation (2.2) under the paper's condition
$a \in \mathbb{C} \setminus -\mathbb{N}_0$: `(ascPochhammer ℂ n).eval a = Γ(a + n) / Γ(a)`. -/
theorem ascPochhammer_eval_eq_gamma_div_of_forall_add_nat_ne_zero {a : ℂ}
    (ha : ∀ k : ℕ, a + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval a = Complex.Gamma (a + (n : ℂ)) / Complex.Gamma a := by
  refine ascPochhammer_eval_eq_gamma_div n (fun k _ ↦ ha k) ?_
  refine Complex.Gamma_ne_zero fun m hm ↦ ha m ?_
  rw [hm, neg_add_cancel]

/-- Multiplicative splitting of the ascending Pochhammer evaluation:
`(a)_{n + m} = (a)_n (a + n)_m`. -/
theorem ascPochhammer_eval_add {R : Type*} [CommSemiring R] (a : R) (n m : ℕ) :
    (ascPochhammer R (n + m)).eval a =
      (ascPochhammer R n).eval a * (ascPochhammer R m).eval (a + (n : R)) := by
  have h := congrArg (Polynomial.eval a) (ascPochhammer_mul (S := R) n m)
  simpa [Polynomial.eval_mul, Polynomial.eval_comp] using h.symm

/-- Left step for ascending Pochhammer evaluation:
`(a)_{n + 1} = a * (a + 1)_n`. -/
theorem ascPochhammer_eval_succ_left {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h := ascPochhammer_eval_add a 1 n
  simpa [add_comm 1 n] using h

/-- The $k$-th coefficient of the denominator-cleared terminating Gauss hypergeometric polynomial
$(c)_m \, {}_2F_1(-m, b; c; z)$:
$$C_{m, k}(b, c) = \frac{(-m)_k (b)_k}{k!} (c + k)_{m - k}.$$ -/
noncomputable def clearedHypergeometricCoeff (m : ℕ) (b c : ℂ) (k : ℕ) : ℂ :=
  ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
    (ascPochhammer ℂ (m - k)).eval (c + (k : ℂ))) / (k.factorial : ℂ)

theorem clearedHypergeometricCoeff_def (m : ℕ) (b c : ℂ) (k : ℕ) :
    clearedHypergeometricCoeff m b c k =
      ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ (m - k)).eval (c + (k : ℂ))) / (k.factorial : ℂ) := by rfl

@[simp]
theorem clearedHypergeometricCoeff_zero (m : ℕ) (b c : ℂ) :
    clearedHypergeometricCoeff m b c 0 = (ascPochhammer ℂ m).eval c := by
  simp [clearedHypergeometricCoeff]

theorem clearedHypergeometricCoeff_of_gt {m k : ℕ} (hmk : m < k) (b c : ℂ) :
    clearedHypergeometricCoeff m b c k = 0 := by
  simp [clearedHypergeometricCoeff, ascPochhammer_eval_neg_natCast_of_lt hmk]

/-- The denominator-cleared terminating Gauss hypergeometric polynomial in `ℂ[X]`:
$$F_m(b, c; X) = \sum_{k=0}^m \frac{(-m)_k (b)_k}{k!} (c + k)_{m - k} X^k.$$ -/
noncomputable def clearedHypergeometricPoly (m : ℕ) (b c : ℂ) : ℂ[X] :=
  ∑ k ∈ range (m + 1), C (clearedHypergeometricCoeff m b c k) * X ^ k

theorem clearedHypergeometricPoly_def (m : ℕ) (b c : ℂ) :
    clearedHypergeometricPoly m b c =
      ∑ k ∈ range (m + 1), C (clearedHypergeometricCoeff m b c k) * X ^ k := by rfl

@[simp]
theorem clearedHypergeometricPoly_zero (b c : ℂ) :
    clearedHypergeometricPoly 0 b c = 1 := by
  simp [clearedHypergeometricPoly]

/-- Evaluation of the denominator-cleared terminating Gauss hypergeometric polynomial at `z : ℂ`:
$$F_m(b, c; z) = \sum_{k=0}^m \frac{(-m)_k (b)_k}{k!} (c + k)_{m - k} z^k.$$ -/
noncomputable def clearedHypergeometric (m : ℕ) (b c z : ℂ) : ℂ :=
  ∑ k ∈ range (m + 1), clearedHypergeometricCoeff m b c k * z ^ k

theorem clearedHypergeometric_def (m : ℕ) (b c z : ℂ) :
    clearedHypergeometric m b c z =
      ∑ k ∈ range (m + 1), clearedHypergeometricCoeff m b c k * z ^ k := by rfl

@[simp]
theorem eval_clearedHypergeometricPoly (m : ℕ) (b c z : ℂ) :
    (clearedHypergeometricPoly m b c).eval z = clearedHypergeometric m b c z := by
  unfold clearedHypergeometricPoly clearedHypergeometric
  induction m with
  | zero => simp
  | succ k _ =>
    have hsum : ∀ n : ℕ,
        (∑ j ∈ range n, C (clearedHypergeometricCoeff (k + 1) b c j) * X ^ j).eval z =
          ∑ j ∈ range n, clearedHypergeometricCoeff (k + 1) b c j * z ^ j := by
      intro n
      induction n with
      | zero => simp
      | succ r ihr => simp [sum_range_succ, ihr]
    exact hsum (k + 2)

@[simp]
theorem clearedHypergeometric_zero_left (b c z : ℂ) :
    clearedHypergeometric 0 b c z = 1 := by
  simp [clearedHypergeometric]

@[simp]
theorem clearedHypergeometric_eval_zero (m : ℕ) (b c : ℂ) :
    clearedHypergeometric m b c 0 = (ascPochhammer ℂ m).eval c := by
  rw [clearedHypergeometric, sum_range_succ']
  simp

/-- When `(c)_m ≠ 0` (equivalently `∀ k < m, c + k ≠ 0`), `clearedHypergeometric m b c z` equals
the product `(c)_m * ₂F₁ (-m) b c z` of the ascending Pochhammer symbol and Mathlib's
`ordinaryHypergeometric`. -/
theorem clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric
    (m : ℕ) (b c z : ℂ) (hc : ∀ k < m, c + (k : ℂ) ≠ 0) :
    clearedHypergeometric m b c z =
      (ascPochhammer ℂ m).eval c * ordinaryHypergeometric (-(m : ℂ)) b c z := by
  rw [clearedHypergeometric,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range_succ_iff] at hk
  have hsplit : (ascPochhammer ℂ m).eval c =
      (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk]
    exact ascPochhammer_eval_add c k (m - k)
  have hck : (ascPochhammer ℂ k).eval c ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hj, hjeq⟩
    apply hc j (lt_of_lt_of_le hj hk)
    linear_combination hjeq
  rw [clearedHypergeometricCoeff, hsplit]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hck, hfac]

/-- Continuous limit characterization: for every `c : ℂ` (including non-positive integer poles
$c = -N + 1$), `clearedHypergeometric m b c z` is the punctured limit as $c' \to c$ of
$(c')_m \, {}_2F_1(-m, b; c'; z)$. -/
theorem tendsto_ascPochhammer_mul_ordinaryHypergeometric (m : ℕ) (b c z : ℂ) :
    Tendsto (fun c' : ℂ ↦ (ascPochhammer ℂ m).eval c' * ordinaryHypergeometric (-(m : ℂ)) b c' z)
      (𝓝[{c}ᶜ] c) (𝓝 (clearedHypergeometric m b c z)) := by
  have hcont : Continuous (fun c' : ℂ ↦ clearedHypergeometric m b c' z) := by
    unfold clearedHypergeometric clearedHypergeometricCoeff
    have hsum : ∀ n : ℕ, Continuous (fun c' : ℂ ↦ ∑ k ∈ range n,
        ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
          (ascPochhammer ℂ (m - k)).eval (c' + (k : ℂ))) / (k.factorial : ℂ) * z ^ k) := by
      intro n
      induction n with
      | zero => simpa using continuous_const
      | succ k ih =>
        simp only [sum_range_succ]
        refine ih.add ?_
        refine Continuous.mul ?_ continuous_const
        refine Continuous.div_const ?_ _
        refine Continuous.mul continuous_const ?_
        exact (ascPochhammer ℂ (m - k)).continuous.comp (continuous_id.add continuous_const)
    exact hsum (m + 1)
  have hev : (fun c' : ℂ ↦ clearedHypergeometric m b c' z) =ᶠ[𝓝[{c}ᶜ] c]
      (fun c' : ℂ ↦ (ascPochhammer ℂ m).eval c' * ordinaryHypergeometric (-(m : ℂ)) b c' z) := by
    have hopen : IsOpen {c' : ℂ | ∀ k < m, c' = c ∨ c' + (k : ℂ) ≠ 0} := by
      have : {c' : ℂ | ∀ k < m, c' = c ∨ c' + (k : ℂ) ≠ 0} =
          ⋂ k ∈ Set.Iio m, {c' : ℂ | c' = c ∨ c' + (k : ℂ) ≠ 0} := by
        ext c'; simp
      rw [this]
      refine Set.Finite.isOpen_biInter (Set.finite_lt_nat m) fun k _ ↦ ?_
      by_cases hck : c + (k : ℂ) = 0
      · have : {c' : ℂ | c' = c ∨ c' + (k : ℂ) ≠ 0} = Set.univ := by
          ext c'
          simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
          by_cases h : c' = c
          · exact Or.inl h
          · refine Or.inr fun h0 ↦ h ?_
            linear_combination h0 - hck
        rw [this]
        exact isOpen_univ
      · have : {c' : ℂ | c' = c ∨ c' + (k : ℂ) ≠ 0} = {c' : ℂ | c' + (k : ℂ) ≠ 0} := by
          ext c'
          simp only [Set.mem_ofPred, or_iff_right_iff_imp]
          rintro rfl
          exact hck
        rw [this]
        exact isOpen_ne_fun (by fun_prop) continuous_const
    have hmem : c ∈ {c' : ℂ | ∀ k < m, c' = c ∨ c' + (k : ℂ) ≠ 0} := fun k _ ↦ Or.inl rfl
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with c' hc' hne
    have hne' : c' ≠ c := Set.mem_compl_singleton_iff.mp hne
    exact clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric m b c' z
      fun k hk ↦ (hc' k hk).resolve_left hne'
  exact (hcont.tendsto c).mono_left nhdsWithin_le_nhds |>.congr' hev

/-! ### Section 3: Big $-1$ Jacobi Polynomials and Recurrence Coefficients -/

/-- The normalization constant $\kappa_n(\alpha, \beta, c)$ of Equation (3.2)
with the monic odd Pochhammer index $(n + 1)/2$:
- For $n = 2m$ even:
  $$\kappa_{2m} = \frac{(1 - c^2)^m \left(\frac{\alpha+1}{2}\right)_m}
    {\left(m + \frac{\alpha+\beta+2}{2}\right)_m}.$$
- For $n = 2m + 1$ odd:
  $$\kappa_{2m+1} = (c + 1) \frac{(1 - c^2)^m \left(\frac{\alpha+1}{2}\right)_{m+1}}
    {\left(m + \frac{\alpha+\beta+2}{2}\right)_{m+1}}.$$ -/
noncomputable def bigMinusOneJacobiKappa (α β c : ℂ) (n : ℕ) : ℂ :=
  if Even n then
    let m := n / 2
    (1 - c ^ 2) ^ m * (ascPochhammer ℂ m).eval ((α + 1) / 2) /
      (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
  else
    let m := (n - 1) / 2
    (c + 1) * (1 - c ^ 2) ^ m * (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) /
      (ascPochhammer ℂ (m + 1)).eval (((n : ℂ) + α + β + 1) / 2)

theorem bigMinusOneJacobiKappa_def (α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiKappa α β c n =
      if Even n then
        let m := n / 2
        (1 - c ^ 2) ^ m * (ascPochhammer ℂ m).eval ((α + 1) / 2) /
          (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
      else
        let m := (n - 1) / 2
        (c + 1) * (1 - c ^ 2) ^ m * (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) /
          (ascPochhammer ℂ (m + 1)).eval (((n : ℂ) + α + β + 1) / 2) := by rfl

@[simp]
theorem bigMinusOneJacobiKappa_zero (α β c : ℂ) :
    bigMinusOneJacobiKappa α β c 0 = 1 := by
  simp [bigMinusOneJacobiKappa]

/-- The verbatim printed formula for $\kappa_n$ in Equation (3.2) (`\label{eq:kappan}`, line 427),
which uses subscript $(n - 1)/2$ instead of $(n + 1)/2$ in the odd branch. Kept for the errata
counterexample demonstrating that $(n - 1)/2$ fails monicity and Lemma 3.3. -/
noncomputable def bigMinusOneJacobiKappaPaper (α β c : ℂ) (n : ℕ) : ℂ :=
  if Even n then
    let m := n / 2
    (1 - c ^ 2) ^ m * (ascPochhammer ℂ m).eval ((α + 1) / 2) /
      (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
  else
    let m := (n - 1) / 2
    (c + 1) * (1 - c ^ 2) ^ m * (ascPochhammer ℂ m).eval ((α + 1) / 2) /
      (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 1) / 2)

theorem bigMinusOneJacobiKappaPaper_def (α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiKappaPaper α β c n =
      if Even n then
        let m := n / 2
        (1 - c ^ 2) ^ m * (ascPochhammer ℂ m).eval ((α + 1) / 2) /
          (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
      else
        let m := (n - 1) / 2
        (c + 1) * (1 - c ^ 2) ^ m * (ascPochhammer ℂ m).eval ((α + 1) / 2) /
          (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 1) / 2) := by rfl

/-- The argument polynomial $Z(X) = \frac{1 - X^2}{1 - c^2} \in \mathbb{C}[X]$ appearing inside the
hypergeometric representation (3.1) of the big $-1$ Jacobi polynomials. -/
noncomputable def bigMinusOneJacobiArgPoly (c : ℂ) : ℂ[X] :=
  C ((1 - c ^ 2)⁻¹) * (1 - X ^ 2)

theorem bigMinusOneJacobiArgPoly_def (c : ℂ) :
    bigMinusOneJacobiArgPoly c = C ((1 - c ^ 2)⁻¹) * (1 - X ^ 2) := by rfl

@[simp]
theorem eval_bigMinusOneJacobiArgPoly (c x : ℂ) :
    (bigMinusOneJacobiArgPoly c).eval x = (1 - x ^ 2) / (1 - c ^ 2) := by
  simp [bigMinusOneJacobiArgPoly, div_eq_inv_mul]

/-- The monic big $-1$ Jacobi polynomial $Q_n^{(0)}(X; \alpha, \beta, c) \in \mathbb{C}[X]$ defined
by the Gauss hypergeometric representation (3.1)–(3.2),
with the numerator Pochhammer factor $\left(\frac{\alpha+1}{2}\right)_m$ (resp.
$\left(\frac{\alpha+1}{2}\right)_{m+1}$) cleared into the terminating hypergeometric sums via
`clearedHypergeometricPoly` so that the polynomial remains well-defined at negative odd integer
values $\alpha = -2N - 1$. -/
noncomputable def bigMinusOneJacobiPoly (α β c : ℂ) (n : ℕ) : ℂ[X] :=
  let Z := bigMinusOneJacobiArgPoly c
  if Even n then
    let m := n / 2
    let denom := (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
    let term1 := (clearedHypergeometricPoly m (((n : ℂ) + α + β + 2) / 2) ((α + 1) / 2)).comp Z
    let term2 :=
      if m = 0 then (0 : ℂ[X])
      else
        C ((m : ℂ) / (c + 1)) * (1 - X) *
          (clearedHypergeometricPoly (m - 1) (((n : ℂ) + α + β + 2) / 2) ((α + 3) / 2)).comp Z
    C ((1 - c ^ 2) ^ m / denom) * (term1 + term2)
  else
    let m := (n - 1) / 2
    let denom := (ascPochhammer ℂ (m + 1)).eval (((n : ℂ) + α + β + 1) / 2)
    let term1 :=
      C ((α + 1) / 2 + (m : ℂ)) *
        (clearedHypergeometricPoly m (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2)).comp Z
    let term2 :=
      C ((α + β + (n : ℂ) + 1) / (2 * (1 + c))) * (1 - X) *
        (clearedHypergeometricPoly m (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2)).comp Z
    C ((c + 1) * (1 - c ^ 2) ^ m / denom) * (term1 - term2)

theorem bigMinusOneJacobiPoly_def (α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiPoly α β c n =
      let Z := bigMinusOneJacobiArgPoly c
      if Even n then
        let m := n / 2
        let denom := (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
        let term1 := (clearedHypergeometricPoly m (((n : ℂ) + α + β + 2) / 2) ((α + 1) / 2)).comp Z
        let term2 :=
          if m = 0 then (0 : ℂ[X])
          else
            C ((m : ℂ) / (c + 1)) * (1 - X) *
              (clearedHypergeometricPoly (m - 1) (((n : ℂ) + α + β + 2) / 2) ((α + 3) / 2)).comp Z
        C ((1 - c ^ 2) ^ m / denom) * (term1 + term2)
      else
        let m := (n - 1) / 2
        let denom := (ascPochhammer ℂ (m + 1)).eval (((n : ℂ) + α + β + 1) / 2)
        let term1 :=
          C ((α + 1) / 2 + (m : ℂ)) *
            (clearedHypergeometricPoly m (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2)).comp Z
        let term2 :=
          C ((α + β + (n : ℂ) + 1) / (2 * (1 + c))) * (1 - X) *
            (clearedHypergeometricPoly m (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2)).comp Z
        C ((c + 1) * (1 - c ^ 2) ^ m / denom) * (term1 - term2) := by rfl

@[simp]
theorem bigMinusOneJacobiPoly_zero (α β c : ℂ) :
    bigMinusOneJacobiPoly α β c 0 = 1 := by
  simp [bigMinusOneJacobiPoly]

/-- Pointwise evaluation $Q_n^{(0)}(x; \alpha, \beta, c)$ of the monic big $-1$ Jacobi polynomial
from Equation (3.1). -/
noncomputable def bigMinusOneJacobiEval (α β c : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  let z := (1 - x ^ 2) / (1 - c ^ 2)
  if Even n then
    let m := n / 2
    let denom := (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
    let term1 := clearedHypergeometric m (((n : ℂ) + α + β + 2) / 2) ((α + 1) / 2) z
    let term2 :=
      if m = 0 then (0 : ℂ)
      else
        (m : ℂ) * (1 - x) / (c + 1) *
          clearedHypergeometric (m - 1) (((n : ℂ) + α + β + 2) / 2) ((α + 3) / 2) z
    (1 - c ^ 2) ^ m / denom * (term1 + term2)
  else
    let m := (n - 1) / 2
    let denom := (ascPochhammer ℂ (m + 1)).eval (((n : ℂ) + α + β + 1) / 2)
    let term1 :=
      ((α + 1) / 2 + (m : ℂ)) *
        clearedHypergeometric m (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2) z
    let term2 :=
      (α + β + (n : ℂ) + 1) * (1 - x) / (2 * (1 + c)) *
        clearedHypergeometric m (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2) z
    (c + 1) * (1 - c ^ 2) ^ m / denom * (term1 - term2)

theorem bigMinusOneJacobiEval_def (α β c : ℂ) (n : ℕ) (x : ℂ) :
    bigMinusOneJacobiEval α β c n x =
      let z := (1 - x ^ 2) / (1 - c ^ 2)
      if Even n then
        let m := n / 2
        let denom := (ascPochhammer ℂ m).eval (((n : ℂ) + α + β + 2) / 2)
        let term1 := clearedHypergeometric m (((n : ℂ) + α + β + 2) / 2) ((α + 1) / 2) z
        let term2 :=
          if m = 0 then (0 : ℂ)
          else
            (m : ℂ) * (1 - x) / (c + 1) *
              clearedHypergeometric (m - 1) (((n : ℂ) + α + β + 2) / 2) ((α + 3) / 2) z
        (1 - c ^ 2) ^ m / denom * (term1 + term2)
      else
        let m := (n - 1) / 2
        let denom := (ascPochhammer ℂ (m + 1)).eval (((n : ℂ) + α + β + 1) / 2)
        let term1 :=
          ((α + 1) / 2 + (m : ℂ)) *
            clearedHypergeometric m (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2) z
        let term2 :=
          (α + β + (n : ℂ) + 1) * (1 - x) / (2 * (1 + c)) *
            clearedHypergeometric m (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2) z
        (c + 1) * (1 - c ^ 2) ^ m / denom * (term1 - term2) := by rfl

@[simp]
theorem eval_bigMinusOneJacobiPoly (α β c : ℂ) (n : ℕ) (x : ℂ) :
    (bigMinusOneJacobiPoly α β c n).eval x = bigMinusOneJacobiEval α β c n x := by
  dsimp only [bigMinusOneJacobiPoly, bigMinusOneJacobiEval]
  split_ifs
  · simp only [eval_mul, eval_add, eval_C, eval_comp, eval_clearedHypergeometricPoly,
      eval_bigMinusOneJacobiArgPoly, eval_zero]
  · simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_comp,
      eval_clearedHypergeometricPoly, eval_bigMinusOneJacobiArgPoly]
    ring
  · simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_comp,
      eval_clearedHypergeometricPoly, eval_bigMinusOneJacobiArgPoly]
    ring

@[simp]
theorem bigMinusOneJacobiEval_zero (α β c x : ℂ) :
    bigMinusOneJacobiEval α β c 0 x = 1 := by
  simp [bigMinusOneJacobiEval]

/-- Even-index specialization ($n = 2m$) of `bigMinusOneJacobiEval`. -/
theorem bigMinusOneJacobiEval_two_mul (α β c : ℂ) (m : ℕ) (x : ℂ) :
    bigMinusOneJacobiEval α β c (2 * m) x =
      let z := (1 - x ^ 2) / (1 - c ^ 2)
      let denom := (ascPochhammer ℂ m).eval (((2 * m : ℕ) + α + β + 2) / 2)
      let term1 := clearedHypergeometric m (((2 * m : ℕ) + α + β + 2) / 2) ((α + 1) / 2) z
      let term2 :=
        if m = 0 then (0 : ℂ)
        else
          (m : ℂ) * (1 - x) / (c + 1) *
            clearedHypergeometric (m - 1) (((2 * m : ℕ) + α + β + 2) / 2) ((α + 3) / 2) z
      (1 - c ^ 2) ^ m / denom * (term1 + term2) := by
  simp [bigMinusOneJacobiEval]

/-- Odd-index specialization ($n = 2m + 1$) of `bigMinusOneJacobiEval`. -/
theorem bigMinusOneJacobiEval_two_mul_add_one (α β c : ℂ) (m : ℕ) (x : ℂ) :
    bigMinusOneJacobiEval α β c (2 * m + 1) x =
      let z := (1 - x ^ 2) / (1 - c ^ 2)
      let denom := (ascPochhammer ℂ (m + 1)).eval (((2 * m + 1 : ℕ) + α + β + 1) / 2)
      let term1 :=
        ((α + 1) / 2 + (m : ℂ)) *
          clearedHypergeometric m (((2 * m + 1 : ℕ) + α + β + 1) / 2) ((α + 1) / 2) z
      let term2 :=
        (α + β + (2 * m + 1 : ℕ) + 1) * (1 - x) / (2 * (1 + c)) *
          clearedHypergeometric m (((2 * m + 1 : ℕ) + α + β + 3) / 2) ((α + 3) / 2) z
      (c + 1) * (1 - c ^ 2) ^ m / denom * (term1 - term2) := by
  simp [bigMinusOneJacobiEval]

/-- Equation (3.1): whenever the lower hypergeometric parameter
$\frac{\alpha+1}{2}$ avoids non-positive integer poles (`∀ k ≤ n / 2, (α + 1) / 2 + k ≠ 0`),
`bigMinusOneJacobiEval α β c n x` coincides with the literal Gauss hypergeometric expression (3.1)
multiplied by `bigMinusOneJacobiKappa α β c n`. -/
theorem bigMinusOneJacobiEval_eq_hypergeometric (α β c : ℂ) (n : ℕ) (x : ℂ)
    (hα : ∀ k ≤ n / 2, (α + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval α β c n x =
      let z := (1 - x ^ 2) / (1 - c ^ 2)
      bigMinusOneJacobiKappa α β c n *
        if Even n then
          let m := n / 2
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 2) / 2) ((α + 1) / 2) z +
            (n : ℂ) * (1 - x) / ((c + 1) * (α + 1)) *
              ordinaryHypergeometric (1 - (m : ℂ)) (((n : ℂ) + α + β + 2) / 2) ((α + 3) / 2) z
        else
          let m := (n - 1) / 2
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2) z -
            (α + β + (n : ℂ) + 1) * (1 - x) / ((1 + c) * (α + 1)) *
              ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2) z := by
  have hα0 : α + 1 ≠ 0 := by
    intro h0
    apply hα 0 (Nat.zero_le _)
    rw [h0]
    ring
  by_cases he : Even n
  · set m := n / 2
    have hm_eq : n = 2 * m := (Nat.even_iff.mp he |> Nat.dvd_of_mod_eq_zero |>
      Nat.div_mul_cancel).symm.trans (mul_comm m 2)
    have hn_cast : (n : ℂ) = 2 * (m : ℂ) := by
      conv_lhs => rw [hm_eq]
      push_cast
      ring
    have h1 : clearedHypergeometric m (((n : ℂ) + α + β + 2) / 2) ((α + 1) / 2)
        ((1 - x ^ 2) / (1 - c ^ 2)) =
        (ascPochhammer ℂ m).eval ((α + 1) / 2) *
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 2) / 2) ((α + 1) / 2)
            ((1 - x ^ 2) / (1 - c ^ 2)) :=
      clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric m _ _ _
        (fun k hk ↦ hα k (le_of_lt hk))
    simp only [bigMinusOneJacobiEval, bigMinusOneJacobiKappa, he, ↓reduceIte]
    rw [h1]
    by_cases hm0 : m = 0
    · have hn0 : n = 0 := by omega
      subst hn0
      have hm0' : m = 0 := rfl
      rw [hm0']
      simp
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have h2 : clearedHypergeometric (m - 1) (((n : ℂ) + α + β + 2) / 2) ((α + 3) / 2)
          ((1 - x ^ 2) / (1 - c ^ 2)) =
          (ascPochhammer ℂ (m - 1)).eval ((α + 3) / 2) *
            ordinaryHypergeometric (-((m - 1 : ℕ) : ℂ)) (((n : ℂ) + α + β + 2) / 2) ((α + 3) / 2)
              ((1 - x ^ 2) / (1 - c ^ 2)) := by
        refine clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric (m - 1) _ _ _ ?_
        intro k hk
        have hk1 : k + 1 ≤ m := by omega
        have hshift : (α + 3) / 2 + (k : ℂ) = (α + 1) / 2 + ((k + 1 : ℕ) : ℂ) := by
          push_cast; ring
        rw [hshift]
        exact hα (k + 1) hk1
      have hpoch : (ascPochhammer ℂ m).eval ((α + 1) / 2) =
          ((α + 1) / 2) * (ascPochhammer ℂ (m - 1)).eval ((α + 3) / 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos]
        rw [ascPochhammer_eval_succ_left]
        ring_nf
      have hcast_m1 : (-((m - 1 : ℕ) : ℂ)) = 1 - (m : ℂ) := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
        ring
      rw [ite_eq_right hm0, h2, hcast_m1, hpoch, hn_cast]
      field_simp [hα0]
      ring
  · set m := (n - 1) / 2
    have hm_le : m ≤ n / 2 := Nat.div_le_div_right (Nat.sub_le n 1)
    have h1 : clearedHypergeometric m (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2)
        ((1 - x ^ 2) / (1 - c ^ 2)) =
        (ascPochhammer ℂ m).eval ((α + 1) / 2) *
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2)
            ((1 - x ^ 2) / (1 - c ^ 2)) :=
      clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric m _ _ _
        (fun k hk ↦ hα k (le_trans (le_of_lt hk) hm_le))
    have h2 : clearedHypergeometric m (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2)
        ((1 - x ^ 2) / (1 - c ^ 2)) =
        (ascPochhammer ℂ m).eval ((α + 3) / 2) *
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2)
            ((1 - x ^ 2) / (1 - c ^ 2)) := by
      refine clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric m _ _ _ ?_
      intro k hk
      have hk1 : k + 1 ≤ n / 2 := le_trans (Nat.succ_le_of_lt hk) hm_le
      have hshift : (α + 3) / 2 + (k : ℂ) = (α + 1) / 2 + ((k + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [hshift]
      exact hα (k + 1) hk1
    have hpoch1 : (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) =
        (ascPochhammer ℂ m).eval ((α + 1) / 2) * ((α + 1) / 2 + (m : ℂ)) :=
      ascPochhammer_succ_eval m ((α + 1) / 2)
    have hpoch2 : (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) =
        ((α + 1) / 2) * (ascPochhammer ℂ m).eval ((α + 3) / 2) := by
      rw [ascPochhammer_eval_succ_left]
      ring_nf
    simp only [bigMinusOneJacobiEval, bigMinusOneJacobiKappa, he, ↓reduceIte]
    rw [h1, h2]
    have hterm1 : ((α + 1) / 2 + (m : ℂ)) *
        ((ascPochhammer ℂ m).eval ((α + 1) / 2) *
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2)
            ((1 - x ^ 2) / (1 - c ^ 2))) =
        (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) *
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 1) / 2) ((α + 1) / 2)
            ((1 - x ^ 2) / (1 - c ^ 2)) := by
      rw [hpoch1]; ring
    have hterm2 : (α + β + (n : ℂ) + 1) * (1 - x) / (2 * (1 + c)) *
        ((ascPochhammer ℂ m).eval ((α + 3) / 2) *
          ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2)
            ((1 - x ^ 2) / (1 - c ^ 2))) =
        (ascPochhammer ℂ (m + 1)).eval ((α + 1) / 2) *
          ((α + β + (n : ℂ) + 1) * (1 - x) / ((1 + c) * (α + 1)) *
            ordinaryHypergeometric (-(m : ℂ)) (((n : ℂ) + α + β + 3) / 2) ((α + 3) / 2)
              ((1 - x ^ 2) / (1 - c ^ 2))) := by
      rw [hpoch2]
      field_simp [hα0]
    rw [hterm1, hterm2]
    ring

/-- The three-term recurrence coefficient $b_n(\alpha, \beta, c)$ of Equation (3.4):
- If $n$ is even:
  $$b_n = -c + \frac{(c - 1)n}{\alpha + \beta + 2n} +
    \frac{(c + 1)(\beta + n + 1)}{\alpha + \beta + 2n + 2}.$$
- If $n$ is odd:
  $$b_n = c - \frac{(c - 1)(n + 1)}{\alpha + \beta + 2n + 2} -
    \frac{(c + 1)(\beta + n)}{\alpha + \beta + 2n}.$$ -/
noncomputable def bigMinusOneJacobiRecB (α β c : ℂ) (n : ℕ) : ℂ :=
  if Even n then
    -c + (c - 1) * (n : ℂ) / (α + β + 2 * (n : ℂ)) +
      (c + 1) * (β + (n : ℂ) + 1) / (α + β + 2 * (n : ℂ) + 2)
  else
    c - (c - 1) * ((n : ℂ) + 1) / (α + β + 2 * (n : ℂ) + 2) -
      (c + 1) * (β + (n : ℂ)) / (α + β + 2 * (n : ℂ))

theorem bigMinusOneJacobiRecB_def (α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiRecB α β c n =
      if Even n then
        -c + (c - 1) * (n : ℂ) / (α + β + 2 * (n : ℂ)) +
          (c + 1) * (β + (n : ℂ) + 1) / (α + β + 2 * (n : ℂ) + 2)
      else
        c - (c - 1) * ((n : ℂ) + 1) / (α + β + 2 * (n : ℂ) + 2) -
          (c + 1) * (β + (n : ℂ)) / (α + β + 2 * (n : ℂ)) := by rfl

theorem bigMinusOneJacobiRecB_two_mul (α β c : ℂ) (m : ℕ) :
    bigMinusOneJacobiRecB α β c (2 * m) =
      -c + (c - 1) * ((2 * m : ℕ) : ℂ) / (α + β + 2 * ((2 * m : ℕ) : ℂ)) +
        (c + 1) * (β + ((2 * m : ℕ) : ℂ) + 1) / (α + β + 2 * ((2 * m : ℕ) : ℂ) + 2) := by
  simp [bigMinusOneJacobiRecB]

theorem bigMinusOneJacobiRecB_two_mul_add_one (α β c : ℂ) (m : ℕ) :
    bigMinusOneJacobiRecB α β c (2 * m + 1) =
      c - (c - 1) * (((2 * m + 1 : ℕ) : ℂ) + 1) / (α + β + 2 * ((2 * m + 1 : ℕ) : ℂ) + 2) -
        (c + 1) * (β + ((2 * m + 1 : ℕ) : ℂ)) / (α + β + 2 * ((2 * m + 1 : ℕ) : ℂ)) := by
  simp [bigMinusOneJacobiRecB]

/-- The three-term recurrence coefficient $u_n(\alpha, \beta, c)$ of Equation (3.5):
- If $n$ is even:
  $$u_n = \frac{(c - 1)^2 n (\alpha + \beta + n)}{(\alpha + \beta + 2n)^2}.$$
- If $n$ is odd:
  $$u_n = \frac{(c + 1)^2 (\alpha + n)(\beta + n)}{(\alpha + \beta + 2n)^2}.$$ -/
noncomputable def bigMinusOneJacobiRecU (α β c : ℂ) (n : ℕ) : ℂ :=
  if Even n then
    (c - 1) ^ 2 * (n : ℂ) * (α + β + (n : ℂ)) / (α + β + 2 * (n : ℂ)) ^ 2
  else
    (c + 1) ^ 2 * (α + (n : ℂ)) * (β + (n : ℂ)) / (α + β + 2 * (n : ℂ)) ^ 2

theorem bigMinusOneJacobiRecU_def (α β c : ℂ) (n : ℕ) :
    bigMinusOneJacobiRecU α β c n =
      if Even n then
        (c - 1) ^ 2 * (n : ℂ) * (α + β + (n : ℂ)) / (α + β + 2 * (n : ℂ)) ^ 2
      else
        (c + 1) ^ 2 * (α + (n : ℂ)) * (β + (n : ℂ)) / (α + β + 2 * (n : ℂ)) ^ 2 := by rfl

@[simp]
theorem bigMinusOneJacobiRecU_zero (α β c : ℂ) :
    bigMinusOneJacobiRecU α β c 0 = 0 := by
  simp [bigMinusOneJacobiRecU]

theorem bigMinusOneJacobiRecU_two_mul (α β c : ℂ) (m : ℕ) :
    bigMinusOneJacobiRecU α β c (2 * m) =
      (c - 1) ^ 2 * ((2 * m : ℕ) : ℂ) * (α + β + ((2 * m : ℕ) : ℂ)) /
        (α + β + 2 * ((2 * m : ℕ) : ℂ)) ^ 2 := by
  simp [bigMinusOneJacobiRecU]

theorem bigMinusOneJacobiRecU_two_mul_add_one (α β c : ℂ) (m : ℕ) :
    bigMinusOneJacobiRecU α β c (2 * m + 1) =
      (c + 1) ^ 2 * (α + ((2 * m + 1 : ℕ) : ℂ)) * (β + ((2 * m + 1 : ℕ) : ℂ)) /
        (α + β + 2 * ((2 * m + 1 : ℕ) : ℂ)) ^ 2 := by
  simp [bigMinusOneJacobiRecU]

/-- Real-valued version of $u_n(\alpha, \beta, c)$ for the standard parameter regime
($\alpha, \beta > -1$, $c \in \mathbb{R} \setminus \{\pm 1\}$). -/
noncomputable def bigMinusOneJacobiRecUReal (α β c : ℝ) (n : ℕ) : ℝ :=
  if Even n then
    (c - 1) ^ 2 * (n : ℝ) * (α + β + (n : ℝ)) / (α + β + 2 * (n : ℝ)) ^ 2
  else
    (c + 1) ^ 2 * (α + (n : ℝ)) * (β + (n : ℝ)) / (α + β + 2 * (n : ℝ)) ^ 2

theorem bigMinusOneJacobiRecUReal_def (α β c : ℝ) (n : ℕ) :
    bigMinusOneJacobiRecUReal α β c n =
      if Even n then
        (c - 1) ^ 2 * (n : ℝ) * (α + β + (n : ℝ)) / (α + β + 2 * (n : ℝ)) ^ 2
      else
        (c + 1) ^ 2 * (α + (n : ℝ)) * (β + (n : ℝ)) / (α + β + 2 * (n : ℝ)) ^ 2 := by rfl

@[simp]
theorem ofReal_bigMinusOneJacobiRecUReal (α β c : ℝ) (n : ℕ) :
    (bigMinusOneJacobiRecUReal α β c n : ℂ) = bigMinusOneJacobiRecU α β c n := by
  unfold bigMinusOneJacobiRecUReal bigMinusOneJacobiRecU
  split_ifs <;> push_cast <;> rfl

/-- Standard-parameter positivity of $u_n$ (Section 3, lines 489–494): for real $c \ne \pm 1$ and
$\alpha, \beta > -1$, the recurrence coefficient $u_n(\alpha, \beta, c)$ is strictly positive for
all $n \ge 1$. -/
theorem bigMinusOneJacobiRecUReal_pos {α β c : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1) {n : ℕ} (hn : 1 ≤ n) :
    0 < bigMinusOneJacobiRecUReal α β c n := by
  unfold bigMinusOneJacobiRecUReal
  split_ifs with he
  · obtain ⟨m, rfl⟩ := he
    have hm : 1 ≤ m := by omega
    have hn_ge2 : (2 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ m + m)
    have hnum1 : 0 < (c - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc1)
    have hnum2 : 0 < ((m + m : ℕ) : ℝ) := by linarith
    have hnum3 : 0 < α + β + ((m + m : ℕ) : ℝ) := by linarith
    have hden : 0 < (α + β + 2 * ((m + m : ℕ) : ℝ)) ^ 2 := by
      apply sq_pos_of_pos
      linarith
    positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum1 : 0 < (c + 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hcm1; linarith)
    have hnum2 : 0 < α + (n : ℝ) := by linarith
    have hnum3 : 0 < β + (n : ℝ) := by linarith
    have hden : 0 < (α + β + 2 * (n : ℝ)) ^ 2 := by
      apply sq_pos_of_pos
      linarith
    positivity

/-- Errata counterexample for Section 3, line 491: while $u_n > 0$ for all $n \ge 1$ when
$\alpha, \beta > -1$ and $c \ne \pm 1$, the diagonal recurrence coefficient $b_n$ can be negative
(for example, at $n = 0, \alpha = 1, \beta = 1, c = 2$ — where all denominators
$\alpha + \beta = 2 \ne 0$ and $\alpha + \beta + 2 = 4 \ne 0$ are non-zero — one has
$b_0 = -1 / 2 < 0$). -/
theorem bigMinusOneJacobiRecB_neg_counterexample :
    bigMinusOneJacobiRecB 1 1 2 0 = -(1 / 2 : ℂ) := by
  rw [bigMinusOneJacobiRecB]
  simp
  norm_num

/-! ### Remark 3.1: Degenerate Non-Standard Negative Odd Integer Parameters -/

/-- Remark 3.1, first case: if $\alpha = -2N + 1$ for $N \ge 1$, then
$u_{2N - 1}(\alpha, \beta, c) = 0$. -/
theorem bigMinusOneJacobiRecU_eq_zero_of_alpha_eq_neg_two_mul_add_one
    {N : ℕ} (hN : 1 ≤ N) (β c : ℂ) :
    bigMinusOneJacobiRecU (-2 * (N : ℂ) + 1) β c (2 * N - 1) = 0 := by
  rcases Nat.exists_eq_add_of_le hN with ⟨k, rfl⟩
  have hodd : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
  rw [hodd, bigMinusOneJacobiRecU_two_mul_add_one]
  have hzero : (-2 * ((1 + k : ℕ) : ℂ) + 1) + ((2 * k + 1 : ℕ) : ℂ) = 0 := by
    push_cast; ring
  rw [hzero, mul_zero, zero_mul, zero_div]

/-- Remark 3.1, second case: if $\beta = -2N + 1$ for $N \ge 1$, then
$u_{2N - 1}(\alpha, \beta, c) = 0$. -/
theorem bigMinusOneJacobiRecU_eq_zero_of_beta_eq_neg_two_mul_add_one
    {N : ℕ} (hN : 1 ≤ N) (α c : ℂ) :
    bigMinusOneJacobiRecU α (-2 * (N : ℂ) + 1) c (2 * N - 1) = 0 := by
  rcases Nat.exists_eq_add_of_le hN with ⟨k, rfl⟩
  have hodd : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
  rw [hodd, bigMinusOneJacobiRecU_two_mul_add_one]
  have hzero : (-2 * ((1 + k : ℕ) : ℂ) + 1) + ((2 * k + 1 : ℕ) : ℂ) = 0 := by
    push_cast; ring
  rw [hzero, mul_zero, zero_div]

/-- Shifted index form of Remark 3.1 used in Lemma 3.3, Lemma 3.4, and
Theorem 3.5: if $\alpha = -2N - 1$ for $N \in \mathbb{N}_0$, then
$u_{2N + 1}(-2N - 1, \beta, c) = 0$. -/
theorem bigMinusOneJacobiRecU_two_mul_add_one_alpha_neg (N : ℕ) (β c : ℂ) :
    bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (2 * N + 1) = 0 := by
  rw [bigMinusOneJacobiRecU_two_mul_add_one]
  have hzero : (-2 * (N : ℂ) - 1) + ((2 * N + 1 : ℕ) : ℂ) = 0 := by
    push_cast; ring
  rw [hzero, mul_zero, zero_mul, zero_div]

/-- Shifted index form of Remark 3.1 for $\beta = -2N - 1$:
$u_{2N + 1}(\alpha, -2N - 1, c) = 0$. -/
theorem bigMinusOneJacobiRecU_two_mul_add_one_beta_neg (N : ℕ) (α c : ℂ) :
    bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c (2 * N + 1) = 0 := by
  rw [bigMinusOneJacobiRecU_two_mul_add_one]
  have hzero : (-2 * (N : ℂ) - 1) + ((2 * N + 1 : ℕ) : ℂ) = 0 := by
    push_cast; ring
  rw [hzero, mul_zero, zero_div]

/-- Non-vanishing of $u_k(-2N - 1, \beta, c)$ for $1 \le k \le 2N$ (used in Step (i) of
Theorem 3.5, line 796), provided $c \ne \pm 1$ and $\beta$ avoids the finite set of degenerate
values where $\beta + k = 0$, $\beta - 2N - 1 + k = 0$, or $\beta - 2N - 1 + 2k = 0$. -/
theorem bigMinusOneJacobiRecU_ne_zero_of_le_two_mul {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ 2 * N)
    {β c : ℂ} (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ1 : -2 * (N : ℂ) - 1 + β + (k : ℂ) ≠ 0)
    (hβ2 : β + (k : ℂ) ≠ 0)
    (hβ3 : -2 * (N : ℂ) - 1 + β + 2 * (k : ℂ) ≠ 0) :
    bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c k ≠ 0 := by
  unfold bigMinusOneJacobiRecU
  split_ifs with he
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hβ1) (pow_ne_zero 2 hβ3)
    · exact pow_ne_zero 2 (sub_ne_zero.mpr hc1)
    · exact Nat.cast_ne_zero.mpr (by omega)
  · refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hβ2) (pow_ne_zero 2 hβ3)
    · exact pow_ne_zero 2 (by intro h; apply hcm1; linear_combination h)
    · intro h
      have hcast : (k : ℂ) = 2 * (N : ℂ) + 1 := by linear_combination h
      have hnat : k = 2 * N + 1 := by exact_mod_cast hcast
      omega

end Papers.arxiv_2308_13583
