module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, Dominic Widdows,
   "Mod2VQLS: a Variational Quantum Algorithm for Solving Systems of Linear Equations Modulo 2",
   arXiv:2311.12771 (v1), https://arxiv.org/abs/2311.12771v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2311_12771.VariationalAnsatz
public import TauCeti.QuantumGroups.QuantumInteger.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Optimal Variational Parameters via Quantum Integers

This module formalizes the quantum-integer analysis of the Rotations ansatz $V(\theta)$ in
Section 4.1 of Aboumrad and Widdows (`arXiv:2311.12771v1`) under
standard Lean axioms, using the symmetric quantum integers `TauCeti.quantumInteger` from
`TauCeti.QuantumGroups.QuantumInteger.Basic`:

1. **Primitive $8n$-th root of unity and $q$-integer amplitudes** (Definition 1 and lines 480–485):
   proving `IsPrimitiveRoot (primitiveRoot8n n) (8 * n)` for $\xi = e^{i\pi/(4n)}$ ($n \ge 1$),
   the symmetric Laurent polynomial expansion $[m]_\xi = \sum_{j=0}^{m-1} \xi^{2j + 1 - m}$, and the
   product formula $\alpha_x(\theta) = [2n]_\xi^{-n} \prod_{j=1}^n [2n(1 - x_j) + p_j]_\xi$ at
   $\theta_j = \frac{\pi}{2n} p_j$.
2. **Lemma 4** and **Relation (6)**:
   $[3n]_\xi = [n]_\xi = [2n]_\xi / \sqrt{2}$, $[4kn]_\xi = 0$ for all $k \in \mathbb{Z}$, and
   $[(4m + r)n]_\xi = (-1)^m [rn]_\xi$ via Kassel's summation rule (`TauCeti.quantumInteger_add`).
3. **Theorem 5**:
   - Basis-state parameters $p = 2n x'$ ($x' \in \mathbb{F}_2^n$): $|\psi(\theta)\rangle =
     |x'\rangle|Ax'\rangle$, achieving global minimum $\widehat{C}(\theta) = 0$ when $Ax' = b$ and
     global maximum $\widehat{C}(\theta) = 1$ when $Ax' \ne b$.
   - Uniform odd parameters $p_1 = \cdots = p_n = kn$ ($k$ odd): unconditional cardinality formula
     $\widehat{C}(\theta) = 1 - |A^{-1}(b)| / 2^n$, rank formula
     $\widehat{C}(\theta) = 1 - 2^{-\mathrm{rk}(A)}$ for consistent systems $Ax = b$, full
     consistent/inconsistent dichotomy, and concrete $2 \times 2$ counterexample when $Ax = b$ is
     inconsistent.
4. **Concrete instantiation on Example 1**: rank $\mathrm{rk}(A) = 2$,
   exact global minimum $\widehat{C} = 0$, and uniform-superposition cost $\widehat{C} = 3/4$.

## Main declarations

- `Papers.arxiv_2311_12771.primitiveRoot8n`,
  `Papers.arxiv_2311_12771.isPrimitiveRoot_primitiveRoot8n`,
  `Papers.arxiv_2311_12771.quantumInteger_primitiveRoot8n_natCast_eq_sum`,
  `Papers.arxiv_2311_12771.cos_sin_pow_eq_quantumInteger_div`,
  `Papers.arxiv_2311_12771.rotationsAmplitude_eq_quantumInteger`.
- `Papers.arxiv_2311_12771.quantumInteger_three_mul_primitiveRoot8n`,
  `Papers.arxiv_2311_12771.quantumInteger_mul_primitiveRoot8n_eq_div_sqrt`,
  `Papers.arxiv_2311_12771.quantumInteger_four_mul_primitiveRoot8n`,
  `Papers.arxiv_2311_12771.lem_q_int_rels`,
  `Papers.arxiv_2311_12771.quantumInteger_four_mul_add_primitiveRoot8n`.
- `Papers.arxiv_2311_12771.optimalParams_basis_state_eq`,
  `Papers.arxiv_2311_12771.optimalParams_basis_solution`,
  `Papers.arxiv_2311_12771.optimalParams_basis_nonsolution`,
  `Papers.arxiv_2311_12771.optimalParams_uniform_odd_card`,
  `Papers.arxiv_2311_12771.card_solutionSet_eq_two_pow_sub_rank`,
  `Papers.arxiv_2311_12771.optimalParams_uniform_odd_rank`,
  `Papers.arxiv_2311_12771.optimalParams_uniform_odd_dichotomy`,
  `Papers.arxiv_2311_12771.normSq_inner_uniform_odd_eq`,
  `Papers.arxiv_2311_12771.thm_optimal_params_inconsistent_counterexample`.
- `Papers.arxiv_2311_12771.exampleMatrix_rank`,
  `Papers.arxiv_2311_12771.exampleMatrix_optimal_basis_cost`,
  `Papers.arxiv_2311_12771.exampleMatrix_optimal_uniform_cost`.

## Source correspondence

- `linear_systems_mod_2.tex`, Section 4.1, Definition 1 (lines 473–478), amplitude identity
  (lines 480–485),
  Lemma 4 (`\label{lem:q int rels}`, lines 490–508), Relation (6) (`\label{eq:q int sum}`,
  lines 536–539), and Theorem 5 (`\label{thm:optimal params}`, lines 510–556) of
  `arXiv:2311.12771v1`.

## Formalization Notes

- Theorem 5, second claim (`\label{thm:optimal params}`, lines 514–515 of `linear_systems_mod_2.tex`
  in `arXiv:2311.12771v1`): the identity $\widehat{C}(\theta) = 1 - 2^{-\mathrm{rk}(A)}$ at
  $p_1 = \cdots = p_n = kn$ ($k$ odd) uses consistency of $Ax = b$ in line 551 of the proof to
  identify $A^{-1}(b)$ with an affine coset of $\ker A$; when $Ax = b$ is inconsistent,
  $A^{-1}(b) = \emptyset$ and $\widehat{C}(\theta) = 1 \ne 1 - 2^{-\mathrm{rk}(A)}$
  (`optimalParams_uniform_odd_rank`, `optimalParams_uniform_odd_dichotomy`,
  `thm_optimal_params_inconsistent_counterexample`).
-/

public section

open scoped BigOperators InnerProductSpace
open TauCeti

namespace Papers.arxiv_2311_12771

/-! ### 1. Primitive $8n$-th root of unity and $q$-integer amplitudes -/

section QuantumIntegerAmplitudes

/-- Complex root of unity $\xi = e^{\frac{i\pi}{4n}} \in \mathbb{C}$. -/
noncomputable def primitiveRoot8n (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / (4 * n))

lemma primitiveRoot8n_def (n : ℕ) :
    primitiveRoot8n n = Complex.exp (Complex.I * Real.pi / (4 * n)) := by rfl

lemma primitiveRoot8n_ne_zero (n : ℕ) : primitiveRoot8n n ≠ 0 :=
  Complex.exp_ne_zero _

/-- For $n \ge 1$, $\xi = e^{\frac{i\pi}{4n}}$ is a primitive $8n$-th root of unity in
$\mathbb{C}$. -/
theorem isPrimitiveRoot_primitiveRoot8n {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (primitiveRoot8n n) (8 * n) := by
  rw [primitiveRoot8n_def]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : Complex.I * Real.pi / (4 * (n : ℂ)) =
      2 * Real.pi * Complex.I / ((8 * n : ℕ) : ℂ) := by
    push_cast
    field_simp [hn0]
    ring
  rw [heq]
  exact Complex.isPrimitiveRoot_exp (8 * n) (by positivity)

lemma primitiveRoot8n_zpow (n : ℕ) (r : ℤ) :
    primitiveRoot8n n ^ r = Complex.exp ((r * Real.pi / (4 * n) : ℝ) * Complex.I) := by
  rw [primitiveRoot8n_def, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma primitiveRoot8n_zpow_sub_neg (n : ℕ) (r : ℤ) :
    primitiveRoot8n n ^ r - primitiveRoot8n n ^ (-r) =
      2 * Complex.I * Real.sin (r * Real.pi / (4 * n)) := by
  rw [primitiveRoot8n_zpow, primitiveRoot8n_zpow]
  set x : ℝ := r * Real.pi / (4 * n)
  have hneg : ((-r : ℤ) : ℝ) * Real.pi / (4 * n) = -x := by
    dsimp [x]
    push_cast
    ring
  rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

lemma primitiveRoot8n_sub_inv (n : ℕ) :
    primitiveRoot8n n - (primitiveRoot8n n)⁻¹ =
      2 * Complex.I * Real.sin (Real.pi / (4 * n)) := by
  simpa using primitiveRoot8n_zpow_sub_neg n 1

private lemma sin_pi_div_four_mul_ne_zero {n : ℕ} (hn : 0 < n) :
    (Real.sin (Real.pi / (4 * (n : ℝ))) : ℂ) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have harg_pos : 0 < Real.pi / (4 * (n : ℝ)) := by positivity
  have harg_lt_pi : Real.pi / (4 * (n : ℝ)) < Real.pi := by
    have h4n : (1 : ℝ) < 4 * (n : ℝ) := by linarith
    exact div_lt_self Real.pi_pos h4n
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi))

lemma primitiveRoot8n_sub_inv_ne_zero {n : ℕ} (hn : 0 < n) :
    primitiveRoot8n n - (primitiveRoot8n n)⁻¹ ≠ 0 := by
  rw [primitiveRoot8n_sub_inv]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (sin_pi_div_four_mul_ne_zero hn)

/-- Trigonometric ratio representation $[r]_\xi = \frac{\sin(r\pi/(4n))}{\sin(\pi/(4n))}$ for
$\xi = e^{i\pi/(4n)}$. -/
theorem quantumInteger_primitiveRoot8n_eq_sin_div (n : ℕ) (r : ℤ) :
    quantumInteger (primitiveRoot8n n) r =
      (Real.sin (r * Real.pi / (4 * n)) : ℂ) / (Real.sin (Real.pi / (4 * n)) : ℂ) := by
  rw [quantumInteger_def, primitiveRoot8n_zpow_sub_neg, primitiveRoot8n_sub_inv]
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [mul_div_mul_left _ _ h2i]

/-- Symmetric Laurent polynomial expansion $[m]_\xi = \sum_{j=0}^{m-1} \xi^{2j + 1 - m}$ for any
$m \in \mathbb{N}$ and $n \ge 1$. -/
theorem quantumInteger_primitiveRoot8n_natCast_eq_sum {n : ℕ} (hn : 0 < n) (m : ℕ) :
    quantumInteger (primitiveRoot8n n) m =
      ∑ j ∈ Finset.range m, primitiveRoot8n n ^ (2 * (j : ℤ) + 1 - (m : ℤ)) :=
  quantumInteger_natCast_eq_sum (primitiveRoot8n_sub_inv_ne_zero hn) m

/-- Evaluation $[2n]_\xi = \frac{1}{\sin(\pi/(4n))}$ for $\xi = e^{i\pi/(4n)}$ and $n \ge 1$. -/
lemma quantumInteger_two_mul_primitiveRoot8n {n : ℕ} (hn : 0 < n) :
    quantumInteger (primitiveRoot8n n) (2 * n) =
      1 / (Real.sin (Real.pi / (4 * n)) : ℂ) := by
  rw [quantumInteger_primitiveRoot8n_eq_sin_div]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : ((2 * (n : ℕ) : ℤ) : ℝ) * Real.pi / (4 * n) = Real.pi / 2 := by
    push_cast
    field_simp [hn0]
    ring
  rw [harg, Real.sin_pi_div_two, Complex.ofReal_one]

lemma quantumInteger_two_mul_primitiveRoot8n_ne_zero {n : ℕ} (hn : 0 < n) :
    quantumInteger (primitiveRoot8n n) (2 * n) ≠ 0 := by
  rw [quantumInteger_two_mul_primitiveRoot8n hn]
  exact one_div_ne_zero (sin_pi_div_four_mul_ne_zero hn)

/-- Single-qubit quantum-integer identity: for $n \ge 1$, $\theta_j = \frac{\pi}{2n} p_j$
($p_j \in \mathbb{Z}$), and $x_j \in \mathbb{F}_2$,
$$\cos(\theta_j / 2)^{1 - x_j} \sin(\theta_j / 2)^{x_j}
  = \frac{[2n(1 - x_j) + p_j]_\xi}{[2n]_\xi}.$$ -/
theorem cos_sin_pow_eq_quantumInteger_div {n : ℕ} (hn : 0 < n) (p_j : ℤ) (x_j : ZMod 2) :
    ((Real.cos ((Real.pi / (2 * n) * p_j) / 2) ^ (1 - x_j.val) *
        Real.sin ((Real.pi / (2 * n) * p_j) / 2) ^ x_j.val : ℝ) : ℂ) =
      quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - (x_j.val : ℤ)) + p_j) /
        quantumInteger (primitiveRoot8n n) (2 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [quantumInteger_primitiveRoot8n_eq_sin_div, quantumInteger_two_mul_primitiveRoot8n hn,
    div_div_div_cancel_right₀ (sin_pi_div_four_mul_ne_zero hn), div_one]
  have hhalf : (Real.pi / (2 * (n : ℝ)) * (p_j : ℝ)) / 2 =
      (p_j : ℝ) * Real.pi / (4 * (n : ℝ)) := by
    field_simp [hn0]
    ring
  rcases zmod_two_eq_zero_or_one x_j with hxj | hxj
  · simp only [hxj, ZMod.val_zero, tsub_zero, pow_one, pow_zero, mul_one, Nat.cast_zero, hhalf]
    have harg : ((2 * (n : ℤ) + p_j : ℤ) : ℝ) * Real.pi / (4 * (n : ℝ)) =
        (p_j : ℝ) * Real.pi / (4 * (n : ℝ)) + Real.pi / 2 := by
      push_cast
      field_simp [hn0]
      ring
    rw [harg, Real.sin_add_pi_div_two]
  · have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp [hxj, hv1, hhalf]

/-- Product-of-quantum-integers formula for $\alpha_x(\theta)$ at
$\theta_j = \frac{\pi}{2n} p_j$ ($p \in \mathbb{Z}^n$, $n \ge 1$):
$$\alpha_x(\theta) = \frac{1}{[2n]_\xi^n} \prod_{j=1}^n [2n(1 - x_j) + p_j]_\xi.$$ -/
theorem rotationsAmplitude_eq_quantumInteger {n : ℕ} (hn : 0 < n)
    (p : Fin n → ℤ) (x : Fin n → ZMod 2) :
    (rotationsAmplitude x (fun j ↦ Real.pi / (2 * n) * p j) : ℂ) =
      (∏ j : Fin n,
        quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j)) /
        quantumInteger (primitiveRoot8n n) (2 * n) ^ n := by
  rw [rotationsAmplitude_eq_pow, Complex.ofReal_prod]
  calc
    ∏ j : Fin n,
        ((Real.cos ((Real.pi / (2 * n) * p j) / 2) ^ (1 - (x j).val) *
            Real.sin ((Real.pi / (2 * n) * p j) / 2) ^ (x j).val : ℝ) : ℂ)
      = ∏ j : Fin n,
          (quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j) /
            quantumInteger (primitiveRoot8n n) (2 * n)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact cos_sin_pow_eq_quantumInteger_div hn (p j) (x j)
    _ = (∏ j : Fin n,
          quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j)) /
          (∏ _j : Fin n, quantumInteger (primitiveRoot8n n) (2 * n)) :=
          Finset.prod_div_distrib _ _
    _ = (∏ j : Fin n,
          quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j)) /
          quantumInteger (primitiveRoot8n n) (2 * n) ^ n := by
          simp

end QuantumIntegerAmplitudes

/-! ### 2. Quantum-integer identities at $\xi = e^{i\pi/(4n)}$ and Kassel summation rule -/

section QuantumIntegerIdentities

/-- Symmetry identity $[3n]_\xi = [n]_\xi$ for $\xi = e^{i\pi/(4n)}$ ($n \ge 1$). -/
theorem quantumInteger_three_mul_primitiveRoot8n {n : ℕ} (hn : 0 < n) :
    quantumInteger (primitiveRoot8n n) (3 * n) = quantumInteger (primitiveRoot8n n) n := by
  rw [quantumInteger_primitiveRoot8n_eq_sin_div, quantumInteger_primitiveRoot8n_eq_sin_div]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h3 : ((3 * (n : ℕ) : ℤ) : ℝ) * Real.pi / (4 * n) = Real.pi - Real.pi / 4 := by
    push_cast
    field_simp [hn0]
    ring
  have h1 : ((n : ℤ) : ℝ) * Real.pi / (4 * n) = Real.pi / 4 := by
    push_cast
    field_simp [hn0]
  rw [h3, h1, Real.sin_pi_sub]

/-- Scaling identity $[n]_\xi = [2n]_\xi / \sqrt{2}$ for $\xi = e^{i\pi/(4n)}$ ($n \ge 1$). -/
theorem quantumInteger_mul_primitiveRoot8n_eq_div_sqrt {n : ℕ} (hn : 0 < n) :
    quantumInteger (primitiveRoot8n n) n =
      quantumInteger (primitiveRoot8n n) (2 * n) / (Real.sqrt 2 : ℂ) := by
  rw [quantumInteger_primitiveRoot8n_eq_sin_div, quantumInteger_two_mul_primitiveRoot8n hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : ((n : ℤ) : ℝ) * Real.pi / (4 * n) = Real.pi / 4 := by
    push_cast
    field_simp [hn0]
  rw [h1, Real.sin_pi_div_four, Complex.ofReal_div, Complex.ofReal_ofNat]
  have h2 : (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
    norm_cast
    exact (Real.mul_self_sqrt (by norm_num)).symm
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  conv_lhs => rw [h2]
  field_simp [hsqrt_ne, sin_pi_div_four_mul_ne_zero hn]

/-- Vanishing identity $[4kn]_\xi = 0$ for all $k \in \mathbb{Z}$ and $\xi = e^{i\pi/(4n)}$
($n \ge 1$). -/
theorem quantumInteger_four_mul_primitiveRoot8n {n : ℕ} (hn : 0 < n) (k : ℤ) :
    quantumInteger (primitiveRoot8n n) (4 * k * n) = 0 := by
  rw [quantumInteger_primitiveRoot8n_eq_sin_div]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : ((4 * k * (n : ℕ) : ℤ) : ℝ) * Real.pi / (4 * n) = (k : ℝ) * Real.pi := by
    push_cast
    field_simp [hn0]
  rw [harg, Real.sin_int_mul_pi, Complex.ofReal_zero, zero_div]

/-- Combined $\xi$-integer identities for $\xi = e^{i\pi/(4n)}$ ($n \ge 1$):
$$[3n]_\xi = [n]_\xi = \frac{[2n]_\xi}{\sqrt{2}}
  \quad\text{and}\quad [4kn]_\xi = 0 \quad (\forall k \in \mathbb{Z}).$$ -/
theorem lem_q_int_rels {n : ℕ} (hn : 0 < n) :
    quantumInteger (primitiveRoot8n n) (3 * n) = quantumInteger (primitiveRoot8n n) n ∧
      quantumInteger (primitiveRoot8n n) n =
        quantumInteger (primitiveRoot8n n) (2 * n) / (Real.sqrt 2 : ℂ) ∧
      ∀ k : ℤ, quantumInteger (primitiveRoot8n n) (4 * k * n) = 0 :=
  ⟨quantumInteger_three_mul_primitiveRoot8n hn,
   quantumInteger_mul_primitiveRoot8n_eq_div_sqrt hn,
   quantumInteger_four_mul_primitiveRoot8n hn⟩

/-- Periodicity identity $[(4m + r)n]_\xi = (-1)^m [rn]_\xi$ for all $m, r \in \mathbb{Z}$ and
$n \ge 1$, derived from Kassel's summation rule `[s + t]_q = q^s [t]_q + q^{-t} [s]_q`. -/
theorem quantumInteger_four_mul_add_primitiveRoot8n {n : ℕ} (hn : 0 < n) (m r : ℤ) :
    quantumInteger (primitiveRoot8n n) ((4 * m + r) * n) =
      (-1 : ℂ) ^ m * quantumInteger (primitiveRoot8n n) (r * n) := by
  have hsplit : (4 * m + r) * (n : ℤ) = r * n + 4 * m * n := by ring
  rw [hsplit, quantumInteger_add, quantumInteger_four_mul_primitiveRoot8n hn m, mul_zero, zero_add]
  congr 1
  rw [primitiveRoot8n_zpow]
  have hexp : (((-(4 * m * (n : ℤ)) : ℤ) : ℝ) * Real.pi / (4 * n) : ℝ) * Complex.I =
      (-m : ℤ) * (Real.pi * Complex.I) := by
    have hn0c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn0c]
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow]
  have hneg1 : (-1 : ℂ)⁻¹ = -1 := by norm_num
  rw [hneg1]

/-- Reflection identity $[5n]_\xi = -[n]_\xi$ for $\xi = e^{i\pi/(4n)}$ ($n \ge 1$). -/
lemma quantumInteger_five_mul_primitiveRoot8n {n : ℕ} (hn : 0 < n) :
    quantumInteger (primitiveRoot8n n) (5 * n) = -quantumInteger (primitiveRoot8n n) n := by
  have h5 : (5 : ℤ) * (n : ℤ) = (4 * 1 + 1) * n := by ring
  rw [h5, quantumInteger_four_mul_add_primitiveRoot8n hn 1 1]
  simp

end QuantumIntegerIdentities

/-! ### 3. Optimal variational parameters: global minima, global maxima, and rank formula -/

section OptimalParams

private lemma amplitude_basis_eq_indicator {n : ℕ} (hn : 0 < n)
    (x' x : Fin n → ZMod 2) :
    rotationsAmplitude x (fun j ↦ Real.pi / (2 * n) * ((2 * (n : ℤ) * ((x' j).val : ℤ)) : ℝ)) =
      if x = x' then 1 else 0 := by
  let p : Fin n → ℤ := fun j ↦ 2 * (n : ℤ) * ((x' j).val : ℤ)
  have hθ : (fun j ↦ Real.pi / (2 * n) * ((2 * (n : ℤ) * ((x' j).val : ℤ)) : ℝ)) =
      fun j ↦ Real.pi / (2 * n) * p j := by
    ext j
    dsimp [p]
    push_cast
    ring
  rw [hθ]
  have hq2_ne : quantumInteger (primitiveRoot8n n) (2 * n) ≠ 0 :=
    quantumInteger_two_mul_primitiveRoot8n_ne_zero hn
  by_cases hxx' : x = x'
  · subst hxx'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hamp1 : (rotationsAmplitude x (fun j ↦ Real.pi / (2 * n) * p j) : ℂ) = 1 := by
      rw [rotationsAmplitude_eq_quantumInteger hn p x]
      have hprod : (∏ j : Fin n,
          quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j)) =
            quantumInteger (primitiveRoot8n n) (2 * n) ^ n := by
        have hterm : ∀ j : Fin n,
            quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j) =
              quantumInteger (primitiveRoot8n n) (2 * n) := by
          intro j
          congr 1
          dsimp [p]
          ring
        simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, div_self (pow_ne_zero n hq2_ne)]
    exact Complex.ofReal_eq_one.mp hamp1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxx']
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x j₀ ≠ x' j₀ := by
      by_contra hall
      push Not at hall
      exact hxx' (funext hall)
    have hzero_j₀ :
        quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j₀).val : ℤ)) + p j₀) = 0 := by
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      rcases zmod_two_eq_zero_or_one (x j₀) with hx0 | hx1
      · rcases zmod_two_eq_zero_or_one (x' j₀) with hx'0 | hx'1
        · exact absurd (hx0.trans hx'0.symm) hj₀
        · have hidx : 2 * (n : ℤ) * (1 - ((x j₀).val : ℤ)) + p j₀ = 4 * 1 * (n : ℤ) := by
            simp only [hx0, hx'1, ZMod.val_zero, hv1, p]
            ring
          rw [hidx]
          exact quantumInteger_four_mul_primitiveRoot8n hn 1
      · rcases zmod_two_eq_zero_or_one (x' j₀) with hx'0 | hx'1
        · have hidx : 2 * (n : ℤ) * (1 - ((x j₀).val : ℤ)) + p j₀ = 0 := by
            simp only [hx1, hx'0, ZMod.val_zero, hv1, p]
            ring
          rw [hidx]
          exact quantumInteger_zero _
        · exact absurd (hx1.trans hx'1.symm) hj₀
    have hamp0 : (rotationsAmplitude x (fun j ↦ Real.pi / (2 * n) * p j) : ℂ) = 0 := by
      rw [rotationsAmplitude_eq_quantumInteger hn p x]
      have hprod0 : (∏ j : Fin n,
          quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hzero_j₀
      rw [hprod0, zero_div]
    exact Complex.ofReal_eq_zero.mp hamp0

private lemma amplitude_sq_basis_eq_indicator {n : ℕ} (hn : 0 < n)
    (x' x : Fin n → ZMod 2) :
    rotationsAmplitude x
        (fun j ↦ Real.pi / (2 * n) * ((2 * (n : ℤ) * ((x' j).val : ℤ)) : ℝ)) ^ 2 =
      if x = x' then 1 else 0 := by
  rw [amplitude_basis_eq_indicator hn x' x]
  split_ifs <;> norm_num

/-- At the basis-state parameter $p = 2n x'$ ($x' \in \mathbb{F}_2^n$, $n \ge 1$), the Rotations
variational state equals the computational basis state $|x'\rangle|Ax'\rangle$. -/
theorem optimalParams_basis_state_eq {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (x' : Fin n → ZMod 2) :
    let θ : Fin n → ℝ := fun j ↦ Real.pi / (2 * n) * ((2 * (n : ℤ) * ((x' j).val : ℤ)) : ℝ)
    rotationsVariationalState A θ = ketAppend x' (A.mulVec x') := by
  intro θ
  rw [rotationsVariationalState_eq]
  dsimp only [θ]
  simp_rw [amplitude_basis_eq_indicator hn x']
  rw [Finset.sum_eq_single x']
  · simp
  · intro x _ hxx'
    simp [hxx']
  · intro hnot
    exact absurd (Finset.mem_univ x') hnot

/-- When $p = 2n x'$ for a solution $x' \in \mathbb{F}_2^n$ satisfying $Ax' = b$ ($n \ge 1$), the
parameter vector $\theta = \frac{\pi}{2n} p$ achieves $\widehat{C}(\theta) = 0$, which is a global
minimum of $\widehat{C} : \mathbb{R}^n \to \mathbb{R}$. -/
theorem optimalParams_basis_solution {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (x' : Fin n → ZMod 2) (hx' : A.mulVec x' = b) :
    let θ : Fin n → ℝ := fun j ↦ Real.pi / (2 * n) * ((2 * (n : ℤ) * ((x' j).val : ℤ)) : ℝ)
    rotationsCost A b θ = 0 ∧ ∀ θ' : Fin n → ℝ, rotationsCost A b θ ≤ rotationsCost A b θ' := by
  intro θ
  have hmem : x' ∈ solutionSet A b := (mem_solutionSet_iff A b x').mpr hx'
  have hcost : rotationsCost A b θ = 0 := by
    rw [rotationsCost_eq]
    dsimp only [θ]
    simp_rw [amplitude_sq_basis_eq_indicator hn x']
    rw [Finset.sum_ite_eq' (solutionSet A b) x', ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
      sub_self]
  refine ⟨hcost, fun θ' ↦ ?_⟩
  rw [hcost]
  exact rotationsCost_nonneg A b θ'

/-- When $p = 2n x'$ for $x' \in \mathbb{F}_2^n$ satisfying $Ax' \ne b$ ($n \ge 1$), the parameter
vector $\theta = \frac{\pi}{2n} p$ achieves $\widehat{C}(\theta) = 1$, which is a global maximum of
$\widehat{C} : \mathbb{R}^n \to \mathbb{R}$. -/
theorem optimalParams_basis_nonsolution {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (x' : Fin n → ZMod 2) (hx' : A.mulVec x' ≠ b) :
    let θ : Fin n → ℝ := fun j ↦ Real.pi / (2 * n) * ((2 * (n : ℤ) * ((x' j).val : ℤ)) : ℝ)
    rotationsCost A b θ = 1 ∧ ∀ θ' : Fin n → ℝ, rotationsCost A b θ' ≤ rotationsCost A b θ := by
  intro θ
  have hnotmem : x' ∉ solutionSet A b := fun hm ↦ hx' ((mem_solutionSet_iff A b x').mp hm)
  have hcost : rotationsCost A b θ = 1 := by
    rw [rotationsCost_eq]
    dsimp only [θ]
    simp_rw [amplitude_sq_basis_eq_indicator hn x']
    rw [Finset.sum_ite_eq' (solutionSet A b) x', ite_eq_right_iff.mpr fun h ↦ absurd h hnotmem,
      sub_zero]
  refine ⟨hcost, fun θ' ↦ ?_⟩
  rw [hcost]
  exact rotationsCost_le_one A b θ'

private lemma neg_one_zpow_sq (m : ℤ) : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, show m * (2 : ℕ) = 2 * m by ring, zpow_mul, zpow_two,
    neg_one_mul, neg_neg, one_zpow]

private lemma amplitude_sq_uniform_odd_eq {n : ℕ} (hn : 0 < n)
    {k : ℤ} (hk : Odd k) (x : Fin n → ZMod 2) :
    rotationsAmplitude x (fun _ : Fin n ↦ Real.pi / (2 * n) * (k * (n : ℤ))) ^ 2 =
      (2 : ℝ) ^ (-(n : ℤ)) := by
  let p : Fin n → ℤ := fun _ ↦ k * (n : ℤ)
  have hθ : (fun _ : Fin n ↦ Real.pi / (2 * n) * (k * (n : ℤ))) =
      fun j ↦ Real.pi / (2 * n) * p j := by
    ext j
    dsimp [p]
    push_cast
    ring
  rw [hθ]
  set q2 := quantumInteger (primitiveRoot8n n) (2 * n)
  set q1 := quantumInteger (primitiveRoot8n n) n
  have hq2_ne : q2 ≠ 0 := quantumInteger_two_mul_primitiveRoot8n_ne_zero hn
  have hq1_sq : q1 ^ 2 = q2 ^ 2 / 2 := by
    have hrel := quantumInteger_mul_primitiveRoot8n_eq_div_sqrt hn
    change q1 = q2 / (Real.sqrt 2 : ℂ) at hrel
    rw [hrel, div_pow]
    congr 1
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  let m : ℤ := k / 4
  let r : ℤ := k % 4
  have hkr : k = 4 * m + r := by omega
  have hr_cases : r = 1 ∨ r = 3 := by
    obtain ⟨t, rfl⟩ := hk
    dsimp [r]
    omega
  have hkn_sq : quantumInteger (primitiveRoot8n n) (k * n) ^ 2 = q1 ^ 2 := by
    rw [hkr, quantumInteger_four_mul_add_primitiveRoot8n hn m r, mul_pow, neg_one_zpow_sq, one_mul]
    rcases hr_cases with hr1 | hr3
    · rw [hr1, one_mul]
    · rw [hr3, quantumInteger_three_mul_primitiveRoot8n hn]
  have hk2n_sq : quantumInteger (primitiveRoot8n n) ((k + 2) * n) ^ 2 = q1 ^ 2 := by
    rcases hr_cases with hr1 | hr3
    · have hk2 : (k + 2) * (n : ℤ) = (4 * m + 3) * n := by
        calc
          (k + 2) * (n : ℤ) = (4 * m + 1 + 2) * n := by rw [hkr, hr1]
          _ = (4 * m + 3) * n := by ring
      rw [hk2, quantumInteger_four_mul_add_primitiveRoot8n hn m 3, mul_pow, neg_one_zpow_sq,
        one_mul, quantumInteger_three_mul_primitiveRoot8n hn]
    · have hk2 : (k + 2) * (n : ℤ) = (4 * (m + 1) + 1) * n := by
        calc
          (k + 2) * (n : ℤ) = (4 * m + 3 + 2) * n := by rw [hkr, hr3]
          _ = (4 * (m + 1) + 1) * n := by ring
      rw [hk2, quantumInteger_four_mul_add_primitiveRoot8n hn (m + 1) 1, mul_pow, neg_one_zpow_sq,
        one_mul, one_mul]
  have hamp_c :
      ((rotationsAmplitude x (fun j ↦ Real.pi / (2 * n) * p j) ^ 2 : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, rotationsAmplitude_eq_quantumInteger hn p x, div_pow, ← pow_mul,
      ← Finset.prod_pow]
    have hprod : (∏ j : Fin n,
        quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j) ^ 2) =
          (q2 ^ 2 / 2) ^ n := by
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hterm : ∀ j : Fin n,
          quantumInteger (primitiveRoot8n n) (2 * (n : ℤ) * (1 - ((x j).val : ℤ)) + p j) ^ 2 =
            q2 ^ 2 / 2 := by
        intro j
        rw [← hq1_sq]
        rcases zmod_two_eq_zero_or_one (x j) with hxj | hxj
        · have hidx : 2 * (n : ℤ) * (1 - (((x j).val : ℤ))) + p j = (k + 2) * n := by
            simp only [hxj, ZMod.val_zero, Nat.cast_zero, sub_zero, mul_one, p]
            ring
          rw [hidx, hk2n_sq]
        · have hidx : 2 * (n : ℤ) * (1 - (((x j).val : ℤ))) + p j = k * n := by
            simp only [hxj, hv1, Nat.cast_one, sub_self, mul_zero, zero_add, p]
          rw [hidx, hkn_sq]
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    change (q2 ^ 2 / 2) ^ n / q2 ^ (n * 2) = (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ)
    rw [div_pow, pow_mul', div_div, mul_comm (2 ^ n) ((q2 ^ 2) ^ n), ← div_div,
      div_self (pow_ne_zero _ (pow_ne_zero 2 hq2_ne)), Complex.ofReal_zpow, zpow_neg, zpow_natCast,
      one_div]
    push_cast
    rfl
  exact Complex.ofReal_injective hamp_c

/-- At uniform odd parameters $p_1 = \cdots = p_n = kn$ ($k \in \mathbb{Z}$ odd, $n \ge 1$), every
solution $x \in A^{-1}(b)$ has Born probability $|\langle x, b \mid \psi(\theta)\rangle|^2 = 2^{-n}$
and every non-solution $x \notin A^{-1}(b)$ has overlap $0$ with $|x\rangle|b\rangle$. -/
theorem normSq_inner_uniform_odd_eq {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    {k : ℤ} (hk : Odd k) (x : Fin n → ZMod 2) :
    let θ : Fin n → ℝ := fun _ ↦ Real.pi / (2 * n) * (k * (n : ℤ))
    Complex.normSq ⟪ketAppend x b, rotationsVariationalState A θ⟫_ℂ =
      if A.mulVec x = b then (2 : ℝ) ^ (-(n : ℤ)) else 0 := by
  intro θ
  rw [rotationsVariationalState_eq, inner_sum]
  simp_rw [inner_smul_right, inner_ketAppend_ketAppend]
  by_cases hxb : A.mulVec x = b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxb h, Finset.sum_eq_single x]
    · simp only [true_and, hxb, ↓reduceIte, mul_one, Complex.normSq_ofReal, ← sq]
      exact amplitude_sq_uniform_odd_eq hn hk x
    · intro y _ hyx
      have hne : ¬(x = y ∧ b = A.mulVec y) := fun h ↦ hyx h.1.symm
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ x) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxb]
    have hsum0 : (∑ y : Fin n → ZMod 2,
        (rotationsAmplitude y θ : ℂ) * if x = y ∧ b = A.mulVec y then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : ¬(x = y ∧ b = A.mulVec y) := by
        rintro ⟨rfl, rfl⟩
        exact hxb rfl
      simp [hne]
    rw [hsum0, Complex.normSq_zero]

/-- When $p_1 = \cdots = p_n = kn$ for an odd integer $k \in \mathbb{Z}$ ($n \ge 1$), the
variational cost satisfies $\widehat{C}(\theta) = 1 - |A^{-1}(b)| / 2^n$ for any $A$ and $b$. -/
theorem optimalParams_uniform_odd_card {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    {k : ℤ} (hk : Odd k) :
    let θ : Fin n → ℝ := fun _ ↦ Real.pi / (2 * n) * (k * (n : ℤ))
    rotationsCost A b θ = 1 - ((solutionSet A b).card : ℝ) / (2 : ℝ) ^ n := by
  intro θ
  rw [rotationsCost_eq]
  dsimp only [θ]
  simp_rw [amplitude_sq_uniform_odd_eq hn hk]
  rw [Finset.sum_const, nsmul_eq_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Cardinality of the solution set $A^{-1}(b)$ equals $|\ker A|$ whenever $Ax = b$ is consistent,
via the affine translation $v \mapsto x_0 + v$. -/
lemma card_solutionSet_eq_card_ker {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (hcons : ∃ x₀ : Fin n → ZMod 2, A.mulVec x₀ = b) :
    (solutionSet A b).card = Nat.card (LinearMap.ker A.mulVecLin) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hcons
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let e : LinearMap.ker A.mulVecLin ≃ solutionSet A b :=
    { toFun := fun v ↦ ⟨x₀ + v.1, by
        have hv : A.mulVec v.1 = 0 := LinearMap.mem_ker.mp v.2
        simp only [mem_solutionSet_iff, Matrix.mulVec_add, hx₀, hv, add_zero]⟩
      invFun := fun x ↦ ⟨x.1 - x₀, by
        have hx : A.mulVec x.1 = b := (mem_solutionSet_iff A b x.1).mp x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hx, hx₀, sub_self]⟩
      left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left x₀ v.1)
      right_inv := fun x ↦ Subtype.ext (add_sub_cancel x₀ x.1) }
  exact Fintype.card_congr e.symm

/-- Over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, the cardinality of the solution set of a consistent
linear system $Ax = b$ equals $2^{\mathrm{null}(A)} = 2^{n - \mathrm{rk}(A)}$. -/
theorem card_solutionSet_eq_two_pow_sub_rank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (hcons : ∃ x₀ : Fin n → ZMod 2, A.mulVec x₀ = b) :
    (solutionSet A b).card = 2 ^ (n - A.rank) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_solutionSet_eq_card_ker A b hcons, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker A.mulVecLin), ZMod.card]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = n at hrn
  omega

/-- When $p_1 = \cdots = p_n = kn$ for an odd integer $k \in \mathbb{Z}$ ($n \ge 1$) and the binary
linear system $Ax = b$ is consistent, $\widehat{C}(\theta) = 1 - 2^{-\mathrm{rk}(A)}$. -/
theorem optimalParams_uniform_odd_rank {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (hcons : ∃ x₀ : Fin n → ZMod 2, A.mulVec x₀ = b)
    {k : ℤ} (hk : Odd k) :
    let θ : Fin n → ℝ := fun _ ↦ Real.pi / (2 * n) * (k * (n : ℤ))
    rotationsCost A b θ = 1 - (2 : ℝ) ^ (-(A.rank : ℤ)) := by
  intro θ
  rw [optimalParams_uniform_odd_card hn A b hk, card_solutionSet_eq_two_pow_sub_rank A b hcons]
  have hrk : A.rank ≤ n := A.rank_le_width
  have hcast : ((2 ^ (n - A.rank) : ℕ) : ℝ) = (2 : ℝ) ^ (n - A.rank) := by norm_cast
  rw [hcast]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - A.rank) * (2 : ℝ) ^ A.rank := by
    rw [← pow_add, Nat.sub_add_cancel hrk]
  rw [hpow, div_mul_cancel_left₀ (pow_ne_zero _ (by norm_num)), zpow_neg, zpow_natCast]

/-- Unconditional consistent/inconsistent dichotomy at $p_1 = \cdots = p_n = kn$ ($k$ odd,
$n \ge 1$): $\widehat{C}(\theta) = 1 - 2^{-\mathrm{rk}(A)}$ if $Ax = b$ is consistent, and
$\widehat{C}(\theta) = 1$ otherwise. -/
theorem optimalParams_uniform_odd_dichotomy {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    {k : ℤ} (hk : Odd k) :
    let θ : Fin n → ℝ := fun _ ↦ Real.pi / (2 * n) * (k * (n : ℤ))
    rotationsCost A b θ =
      if (∃ x₀ : Fin n → ZMod 2, A.mulVec x₀ = b) then 1 - (2 : ℝ) ^ (-(A.rank : ℤ)) else 1 := by
  intro θ
  by_cases hcons : ∃ x₀ : Fin n → ZMod 2, A.mulVec x₀ = b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcons h]
    exact optimalParams_uniform_odd_rank hn A b hcons hk
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcons, optimalParams_uniform_odd_card hn A b hk]
    have hempty : solutionSet A b = ∅ := by
      ext x
      simp only [mem_solutionSet_iff, Finset.notMem_empty, iff_false]
      exact fun hx ↦ hcons ⟨x, hx⟩
    simp [hempty]

/-- Concrete $2 \times 2$ inconsistent-system counterexample: for
$A = \begin{bmatrix} 1 & 0 \\ 1 & 0 \end{bmatrix}$ and $b = (1, 0)^\top$ over $\mathbb{F}_2$,
$\mathrm{rk}(A) = 1$, $Ax = b$ has no solution, and at $p_1 = p_2 = 2$ ($k = 1$ odd) we have
$\widehat{C}(\theta) = 1 \ne 1 - 2^{-\mathrm{rk}(A)} = 1/2$. -/
theorem thm_optimal_params_inconsistent_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 0], ![1, 0]]
    let b : Fin 2 → ZMod 2 := ![1, 0]
    let θ : Fin 2 → ℝ := fun _ ↦ Real.pi / (2 * (2 : ℕ)) * ((1 : ℤ) * ((2 : ℕ) : ℤ))
    A.rank = 1 ∧ (¬ ∃ x₀ : Fin 2 → ZMod 2, A.mulVec x₀ = b) ∧
      rotationsCost A b θ = 1 ∧
      1 - (2 : ℝ) ^ (-(A.rank : ℤ)) = 1 / 2 := by
  intro A b θ
  have hker_card : (solutionSet A 0).card = 2 := by
    rw [solutionSet_def]
    decide
  have hpow := card_solutionSet_eq_two_pow_sub_rank A 0 ⟨0, Matrix.mulVec_zero A⟩
  rw [hker_card] at hpow
  have hrk_le : A.rank ≤ 2 := A.rank_le_width
  have hrk : A.rank = 1 := by
    have hsub : 2 - A.rank = 1 :=
      Nat.pow_right_injective (a := 2) (by decide) (by simpa using hpow.symm)
    omega
  have hincons : ¬ ∃ x₀ : Fin 2 → ZMod 2, A.mulVec x₀ = b := by
    rintro ⟨x₀, hx₀⟩
    have h0 := congrFun hx₀ 0
    have h1 := congrFun hx₀ 1
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact absurd (by simpa using h0.symm.trans h1 : (1 : ZMod 2) = 0) (by decide)
  have hcost : rotationsCost A b θ = 1 := by
    have hd := optimalParams_uniform_odd_dichotomy (n := 2) (by decide) A b (k := 1) odd_one
    simpa [θ, hincons] using hd
  refine ⟨hrk, hincons, hcost, ?_⟩
  rw [hrk]
  norm_num

end OptimalParams

/-! ### 4. Concrete instantiation on the $2 \times 3$ system of Example 1 -/

section Example1OptimalParams

/-- Rank $\mathrm{rk}(A) = 2$ for the $2 \times 3$ binary matrix `exampleMatrix`. -/
theorem exampleMatrix_rank : exampleMatrix.rank = 2 := by
  have hker_card : (solutionSet exampleMatrix 0).card = 2 := by
    rw [solutionSet_def]
    simp only [exampleMatrix_mulVec]
    decide
  have hpow :=
    card_solutionSet_eq_two_pow_sub_rank exampleMatrix 0 ⟨0, Matrix.mulVec_zero exampleMatrix⟩
  rw [hker_card] at hpow
  have hrk_le : exampleMatrix.rank ≤ 3 := exampleMatrix.rank_le_width
  have hsub : 3 - exampleMatrix.rank = 1 :=
    Nat.pow_right_injective (a := 2) (by decide) (by simpa using hpow.symm)
  omega

/-- Exact global minimum $\widehat{C}(\theta) = 0$ on `exampleMatrix` and $b = (0, 1)^\top$ at the
basis-state parameter $p = 6 \cdot (1, 0, 1)^\top$. -/
theorem exampleMatrix_optimal_basis_cost :
    let b : Fin 2 → ZMod 2 := ![0, 1]
    let x' : Fin 3 → ZMod 2 := ![1, 0, 1]
    let θ : Fin 3 → ℝ := fun j ↦ Real.pi / 6 * ((6 * ((x' j).val : ℤ)) : ℝ)
    rotationsCost exampleMatrix b θ = 0 := by
  intro b x' θ
  have hx' : exampleMatrix.mulVec x' = b := by
    rw [exampleMatrix_mulVec]
    ext i
    fin_cases i <;> decide
  have h := (optimalParams_basis_solution (n := 3) (by decide) exampleMatrix b x' hx').1
  convert h using 2
  ext j
  dsimp [θ]
  push_cast
  ring

/-- Exact uniform-superposition cost $\widehat{C}(\theta) = 1 - 2^{-2} = 3/4$ on `exampleMatrix`
and $b = (0, 1)^\top$ at $p = (3, 3, 3)^\top$, i.e. $\theta_j = \pi / 2$. -/
theorem exampleMatrix_optimal_uniform_cost :
    let b : Fin 2 → ZMod 2 := ![0, 1]
    let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2
    rotationsCost exampleMatrix b θ = 3 / 4 := by
  intro b θ
  have hcons : ∃ x₀ : Fin 3 → ZMod 2, exampleMatrix.mulVec x₀ = b :=
    ⟨![1, 0, 1], by rw [exampleMatrix_mulVec]; ext i; fin_cases i <;> decide⟩
  have h :=
    optimalParams_uniform_odd_rank (n := 3) (by decide) exampleMatrix b hcons (k := 1) odd_one
  have heq : (fun _ : Fin 3 ↦ Real.pi / (2 * (3 : ℕ)) * ((1 : ℤ) * ((3 : ℕ) : ℤ))) = θ := by
    ext j
    dsimp [θ]
    push_cast
    ring
  rw [heq, exampleMatrix_rank] at h
  rw [h]
  norm_num

end Example1OptimalParams

end Papers.arxiv_2311_12771
