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

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Motzkin Polynomials and the Motzkin Integrable Hamiltonian System

This module formalizes the Motzkin polynomial coefficients $t_{n,k}$, the two-variable Motzkin
polynomials $P_n(\alpha, \beta)$, their specialization to the Motzkin numbers
$P_n(1, 1) = M_{n-2}$ (`Nat.motzkin`), the Motzkin Hamiltonian density
$\mathcal{H}_{\mathrm{Motzkin}}(\pi, \phi') = \pi^2 \phi' + \pi \phi'^2$ obtained under the
reparametrization $\alpha = \pi \phi'$, $\beta = \pi + \phi'$, and the resulting equations of
motion in both canonical $(\pi, \phi')$ and symmetric hydrodynamic $(u, v)$ variables.

## Main declarations

- `Papers.arxiv_2304_04500.motzkinCoeff`,
  `Papers.arxiv_2304_04500.motzkinCoeff_mul_factorials`: Motzkin polynomial coefficients
  $t_{n,k} = \binom{n-2}{2k-2} C_{k-1}$ and their exact factorial identity
  $t_{n,k} (n - 2k)! k! (k - 1)! = (n - 2)!$.
- `Papers.arxiv_2304_04500.motzkinPoly`, `Papers.arxiv_2304_04500.motzkinPoly_one`,
  `Papers.arxiv_2304_04500.motzkinPoly_two`, `Papers.arxiv_2304_04500.motzkinPoly_three`,
  `Papers.arxiv_2304_04500.motzkinPoly_four`, `Papers.arxiv_2304_04500.motzkinPoly_five`,
  `Papers.arxiv_2304_04500.motzkinPoly_six`: Motzkin polynomials $P_n(\alpha, \beta)$ and their
  explicit formulas for $1 \le n \le 6$.
- `Papers.arxiv_2304_04500.motzkinPoly_one_one`: specialization $P_n(1, 1) = M_{n-2}$ for
  $n \ge 2$ connecting $P_n$ to `Nat.motzkin`.
- `Papers.arxiv_2304_04500.motzkinDensity`,
  `Papers.arxiv_2304_04500.motzkinPoly_three_reparam`,
  `Papers.arxiv_2304_04500.motzkinIntegral`, `Papers.arxiv_2304_04500.motzkinHamiltonian`:
  reparametrization $\alpha = \pi \phi'$, $\beta = \pi + \phi'$ and the Motzkin Hamiltonian.
- `Papers.arxiv_2304_04500.hasDerivAt_motzkin_pi_rhs`,
  `Papers.arxiv_2304_04500.hasDerivAt_motzkin_phi'_rhs`,
  `Papers.arxiv_2304_04500.hasDerivAt_motzkin_hydro_u`,
  `Papers.arxiv_2304_04500.hasDerivAt_motzkin_hydro_v`: spatial derivative expansions for the
  Motzkin equations of motion in canonical and hydrodynamic coordinates.

## Source correspondence

Source file: `main.tex` (`arXiv:2304.04500v1`, Section 1):

- Eqs. (1)–(2) (`main.tex`, lines 57–63): `motzkinCoeff`, `motzkinCoeff_mul_factorials`,
  `motzkinPoly`, `motzkinPoly_one_one`.
- Eq. (3) (`main.tex`, lines 65–73): `motzkinPoly_one`, `motzkinPoly_two`, `motzkinPoly_three`,
  `motzkinPoly_four`, `motzkinPoly_five`, `motzkinPoly_six`.
- Eqs. (4)–(5) (`\label{motzkinhamiltonian}`, lines 75–83): `motzkinDensity`,
  `motzkinPoly_three_reparam`, `motzkinIntegral`, `motzkinHamiltonian`,
  `motzkinIntegral_three_eq_motzkinHamiltonian`.
- Eqs. (6)–(7) (`\label{motzkineom}`, lines 84–96): `hasDerivAt_motzkin_pi_rhs`,
  `hasDerivAt_motzkin_phi'_rhs`, `hasDerivAt_motzkin_hydro_u`, `hasDerivAt_motzkin_hydro_v`.
-/

public section

open Finset

namespace Papers.arxiv_2304_04500

/-! ### Motzkin polynomial coefficients and polynomials -/

/-- The Motzkin polynomial coefficient $t_{n,k} = \binom{n-2}{2k-2} C_{k-1}$ for
$2 \le 2k \le n$, and `0` outside that range. -/
def motzkinCoeff (n k : ℕ) : ℕ :=
  if 2 ≤ n ∧ 1 ≤ k ∧ 2 * k ≤ n then
    (n - 2).choose (2 * k - 2) * catalan (k - 1)
  else 0

/-- Unfolding lemma for `motzkinCoeff`. -/
theorem motzkinCoeff_def (n k : ℕ) :
    motzkinCoeff n k =
      if 2 ≤ n ∧ 1 ≤ k ∧ 2 * k ≤ n then
        (n - 2).choose (2 * k - 2) * catalan (k - 1)
      else 0 := by
  rw [motzkinCoeff]

@[simp]
theorem motzkinCoeff_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) (k : ℕ) :
    motzkinCoeff n k = 0 := by
  simp [motzkinCoeff_def, Nat.not_le_of_lt hn]

@[simp]
theorem motzkinCoeff_zero_right (n : ℕ) : motzkinCoeff n 0 = 0 := by
  simp [motzkinCoeff_def]

@[simp]
theorem motzkinCoeff_eq_zero_of_two_mul_gt {n k : ℕ} (hk : n < 2 * k) :
    motzkinCoeff n k = 0 := by
  simp [motzkinCoeff_def, Nat.not_le_of_lt hk]

/-- Exact factorial relation $t_{n,k} (n - 2k)! k! (k - 1)! = (n - 2)!$ for $1 \le k$ and
$2k \le n$. -/
theorem motzkinCoeff_mul_factorials {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    motzkinCoeff n k * ((n - 2 * k).factorial * k.factorial * (k - 1).factorial) =
      (n - 2).factorial := by
  have hn2 : 2 ≤ n := by omega
  have hcond : 2 ≤ n ∧ 1 ≤ k ∧ 2 * k ≤ n := ⟨hn2, hk1, hk2⟩
  rw [motzkinCoeff_def]
  simp only [hcond, and_self, ↓reduceIte]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2j : 2 * j ≤ n - 2 := by omega
  have hsub : n - 2 - 2 * j = n - 2 * (j + 1) := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial h2j
  rw [hsub] at hchoose
  have hcat := succ_mul_catalan_eq_centralBinom j
  have hcb : (j + 1) * catalan j * (j.factorial * j.factorial) = (2 * j).factorial := by
    rw [hcat, Nat.centralBinom_eq_two_mul_choose]
    have hj2j : j ≤ 2 * j := by omega
    have h2jj : 2 * j - j = j := by omega
    have hch := Nat.choose_mul_factorial_mul_factorial hj2j
    rw [h2jj] at hch
    linarith [mul_assoc ((2 * j).choose j) j.factorial j.factorial]
  have hfac : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  calc
    (n - 2).choose (2 * (j + 1) - 2) * catalan j *
        ((n - 2 * (j + 1)).factorial * (j + 1).factorial * j.factorial)
      = ((n - 2).choose (2 * j) * (n - 2 * (j + 1)).factorial) *
          ((j + 1) * catalan j * (j.factorial * j.factorial)) := by
        have h2j' : 2 * (j + 1) - 2 = 2 * j := by omega
        rw [h2j', hfac]
        ring
    _ = ((n - 2).choose (2 * j) * (n - 2 * (j + 1)).factorial) * (2 * j).factorial := by
        rw [hcb]
    _ = (n - 2).choose (2 * j) * (2 * j).factorial * (n - 2 * (j + 1)).factorial := by
        ring
    _ = (n - 2).factorial := hchoose

/-- The `n`-th Motzkin polynomial $P_n(\alpha, \beta)$ over a commutative ring `R`, defined by
$P_0(\alpha, \beta) = 0$, $P_1(\alpha, \beta) = \beta$, and
$P_n(\alpha, \beta) = \sum_{k=1}^n \alpha^k \beta^{n - 2k} t_{n,k}$ for $n \ge 2$. -/
def motzkinPoly {R : Type*} [CommRing R] (α β : R) : ℕ → R
  | 0 => 0
  | 1 => β
  | n + 2 =>
    ∑ k ∈ Finset.Icc 1 (n + 2),
      α ^ k * β ^ (n + 2 - 2 * k) * (motzkinCoeff (n + 2) k : R)

@[simp]
theorem motzkinPoly_zero {R : Type*} [CommRing R] (α β : R) :
    motzkinPoly α β 0 = 0 := by
  rw [motzkinPoly]

@[simp]
theorem motzkinPoly_one {R : Type*} [CommRing R] (α β : R) :
    motzkinPoly α β 1 = β := by
  rw [motzkinPoly]

/-- Explicit formula $P_2(\alpha, \beta) = \alpha$. -/
@[simp]
theorem motzkinPoly_two {R : Type*} [CommRing R] (α β : R) :
    motzkinPoly α β 2 = α := by
  rw [show (2 : ℕ) = 0 + 2 by rfl, motzkinPoly]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  simp [motzkinCoeff, catalan_zero]

/-- Explicit formula $P_3(\alpha, \beta) = \alpha \beta$. -/
@[simp]
theorem motzkinPoly_three {R : Type*} [CommRing R] (α β : R) :
    motzkinPoly α β 3 = α * β := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, motzkinPoly]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp [motzkinCoeff, catalan_zero]

/-- Explicit formula $P_4(\alpha, \beta) = \alpha \beta^2 + \alpha^2$. -/
theorem motzkinPoly_four {R : Type*} [CommRing R] (α β : R) :
    motzkinPoly α β 4 = α * β ^ 2 + α ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, motzkinPoly]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp [motzkinCoeff, catalan_zero, catalan_one]

/-- Explicit formula $P_5(\alpha, \beta) = \alpha \beta^3 + 3 \alpha^2 \beta$. -/
theorem motzkinPoly_five {R : Type*} [CommRing R] (α β : R) :
    motzkinPoly α β 5 = α * β ^ 3 + 3 * α ^ 2 * β := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, motzkinPoly]
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have c1 : motzkinCoeff 5 1 = 1 := by simp [motzkinCoeff, catalan_zero]
  have c2 : motzkinCoeff 5 2 = 3 := by simp [motzkinCoeff, catalan_one]
  have c3 : motzkinCoeff 5 3 = 0 := by simp [motzkinCoeff]
  have c4 : motzkinCoeff 5 4 = 0 := by simp [motzkinCoeff]
  have c5 : motzkinCoeff 5 5 = 0 := by simp [motzkinCoeff]
  rw [c1, c2, c3, c4, c5]
  push_cast
  ring

/-- Explicit formula $P_6(\alpha, \beta) = \alpha \beta^4 + 6 \alpha^2 \beta^2 + 2 \alpha^3$. -/
theorem motzkinPoly_six {R : Type*} [CommRing R] (α β : R) :
    motzkinPoly α β 6 = α * β ^ 4 + 6 * α ^ 2 * β ^ 2 + 2 * α ^ 3 := by
  rw [show (6 : ℕ) = 4 + 2 by rfl, motzkinPoly]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have c1 : motzkinCoeff 6 1 = 1 := by simp [motzkinCoeff, catalan_zero]
  have hch42 : Nat.choose 4 2 = 6 := by decide
  have c2 : motzkinCoeff 6 2 = 6 := by simp [motzkinCoeff, catalan_one, hch42]
  have c3 : motzkinCoeff 6 3 = 2 := by simp [motzkinCoeff, catalan_two]
  have c4 : motzkinCoeff 6 4 = 0 := by simp [motzkinCoeff]
  have c5 : motzkinCoeff 6 5 = 0 := by simp [motzkinCoeff]
  have c6 : motzkinCoeff 6 6 = 0 := by simp [motzkinCoeff]
  rw [c1, c2, c3, c4, c5, c6]
  push_cast
  ring

/-- Evaluating $P_n(1, 1)$ for $n \ge 2$ yields the shifted Motzkin number $M_{n-2}$
(`Nat.motzkin (n - 2)`). -/
theorem motzkinPoly_one_one {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    motzkinPoly (1 : R) 1 n = (Nat.motzkin (n - 2) : R) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [motzkinPoly, one_pow, one_mul, Nat.add_sub_cancel]
  norm_cast
  congr 1
  rw [Nat.motzkin_eq_sum_range_choose_mul_catalan]
  have hIcc : Finset.Icc 1 (m + 2) = Finset.Ico (0 + 1) (m + 2 + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, ← Finset.sum_Ico_add' (fun k ↦ motzkinCoeff (m + 2) k) 0 (m + 2) 1,
    ← Finset.range_eq_Ico]
  have hsplit : Finset.range (m + 2) = insert (m + 1) (Finset.range (m + 1)) := by
    rw [Finset.range_add_one]
  rw [hsplit, Finset.sum_insert (Finset.notMem_range_self)]
  have hlast : motzkinCoeff (m + 2) (m + 1 + 1) = 0 := by
    apply motzkinCoeff_eq_zero_of_two_mul_gt
    omega
  rw [hlast, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < m + 1 := Finset.mem_range.mp hj
  by_cases h2j : 2 * j ≤ m
  · have hcond : 2 ≤ m + 2 ∧ 1 ≤ j + 1 ∧ 2 * (j + 1) ≤ m + 2 := by omega
    rw [motzkinCoeff_def]
    simp only [hcond, and_self, ↓reduceIte]
    have hsub1 : m + 2 - 2 = m := by omega
    have hsub2 : 2 * (j + 1) - 2 = 2 * j := by omega
    have hsub3 : j + 1 - 1 = j := by omega
    rw [hsub1, hsub2, hsub3]
  · have hgt : m + 2 < 2 * (j + 1) := by omega
    rw [motzkinCoeff_eq_zero_of_two_mul_gt hgt, Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-! ### Motzkin Hamiltonian density and equations of motion -/

/-- The Motzkin Hamiltonian density $\mathcal{H}_{\mathrm{Motzkin}}(\pi, \phi') =
\pi^2 \phi' + \pi \phi'^2$. -/
def motzkinDensity {R : Type*} [CommRing R] (π φ' : R) : R :=
  π ^ 2 * φ' + π * φ' ^ 2

/-- Unfolding lemma for `motzkinDensity`. -/
theorem motzkinDensity_def {R : Type*} [CommRing R] (π φ' : R) :
    motzkinDensity π φ' = π ^ 2 * φ' + π * φ' ^ 2 := by
  rw [motzkinDensity]

/-- Under $\alpha = \pi \phi'$ and $\beta = \pi + \phi'$, the third Motzkin polynomial equals
the Motzkin Hamiltonian density $\pi^2 \phi' + \pi \phi'^2$. -/
theorem motzkinPoly_three_reparam {R : Type*} [CommRing R] (π φ' : R) :
    motzkinPoly (π * φ') (π + φ') 3 = motzkinDensity π φ' := by
  rw [motzkinPoly_three, motzkinDensity_def]
  ring

/-- The `n`-th Motzkin integral of motion $I_n = \int_{x_0}^{x_1} P_n(\pi \phi', \pi + \phi')\,dx$.
-/
noncomputable def motzkinIntegral (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) : ℝ :=
  ∫ x in x₀..x₁, motzkinPoly (π x * φ' x) (π x + φ' x) n

/-- The Motzkin Hamiltonian $H = \int_{x_0}^{x_1} (\pi^2 \phi' + \pi \phi'^2)\,dx$. -/
noncomputable def motzkinHamiltonian (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  ∫ x in x₀..x₁, motzkinDensity (π x) (φ' x)

/-- The third Motzkin integral $I_3$ coincides with the Motzkin Hamiltonian $H$. -/
theorem motzkinIntegral_three_eq_motzkinHamiltonian (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) :
    motzkinIntegral π φ' x₀ x₁ 3 = motzkinHamiltonian π φ' x₀ x₁ := by
  simp only [motzkinIntegral, motzkinHamiltonian, motzkinPoly_three_reparam]

/-- Spatial derivative of $\partial_{\phi'} \mathcal{H}_{\mathrm{Motzkin}} = \pi^2 + 2 \pi \phi'$,
yielding the right-hand side $2\pi\pi' + 2\pi'\phi' + 2\pi\phi''$ of the Motzkin $\dot{\pi}$
equation. -/
theorem hasDerivAt_motzkin_pi_rhs {π φ' : ℝ → ℝ} {x π_x φ''_x : ℝ}
    (hπ : HasDerivAt π π_x x) (hφ' : HasDerivAt φ' φ''_x x) :
    HasDerivAt (fun y ↦ π y ^ 2 + 2 * π y * φ' y)
      (2 * π x * π_x + 2 * π_x * φ' x + 2 * π x * φ''_x) x := by
  have h1 : HasDerivAt (fun y ↦ π y ^ 2) (2 * π x ^ 1 * π_x) x := hπ.pow 2
  have h2 : HasDerivAt (fun y ↦ (2 * π y) * φ' y)
      ((2 * π_x) * φ' x + (2 * π x) * φ''_x) x := (hπ.const_mul 2).mul hφ'
  convert h1.add h2 using 1
  ring

/-- Spatial derivative of $\partial_{\pi} \mathcal{H}_{\mathrm{Motzkin}} = 2 \pi \phi' + \phi'^2$,
yielding the right-hand side $2\phi'\phi'' + 2\pi'\phi' + 2\pi\phi''$ of the Motzkin
$\dot{\phi'}$ equation. -/
theorem hasDerivAt_motzkin_phi'_rhs {π φ' : ℝ → ℝ} {x π_x φ''_x : ℝ}
    (hπ : HasDerivAt π π_x x) (hφ' : HasDerivAt φ' φ''_x x) :
    HasDerivAt (fun y ↦ 2 * π y * φ' y + φ' y ^ 2)
      (2 * φ' x * φ''_x + 2 * π_x * φ' x + 2 * π x * φ''_x) x := by
  have h1 : HasDerivAt (fun y ↦ (2 * π y) * φ' y)
      ((2 * π_x) * φ' x + (2 * π x) * φ''_x) x := (hπ.const_mul 2).mul hφ'
  have h2 : HasDerivAt (fun y ↦ φ' y ^ 2) (2 * φ' x ^ 1 * φ''_x) x := hφ'.pow 2
  convert h1.add h2 using 1
  ring

/-- Hydrodynamic spatial flux derivative $(u^2 + 2uv)_x = 2uu_x + 2u_x v + 2u v_x$. -/
theorem hasDerivAt_motzkin_hydro_u {u v : ℝ → ℝ} {x ux vx : ℝ}
    (hu : HasDerivAt u ux x) (hv : HasDerivAt v vx x) :
    HasDerivAt (fun y ↦ u y ^ 2 + 2 * u y * v y)
      (2 * u x * ux + 2 * ux * v x + 2 * u x * vx) x :=
  hasDerivAt_motzkin_pi_rhs hu hv

/-- Hydrodynamic spatial flux derivative $(v^2 + 2uv)_x = 2vv_x + 2u_x v + 2u v_x$. -/
theorem hasDerivAt_motzkin_hydro_v {u v : ℝ → ℝ} {x ux vx : ℝ}
    (hu : HasDerivAt u ux x) (hv : HasDerivAt v vx x) :
    HasDerivAt (fun y ↦ v y ^ 2 + 2 * u y * v y)
      (2 * v x * vx + 2 * ux * v x + 2 * u x * vx) x := by
  convert hasDerivAt_motzkin_phi'_rhs hu hv using 2
  ring

end Papers.arxiv_2304_04500
