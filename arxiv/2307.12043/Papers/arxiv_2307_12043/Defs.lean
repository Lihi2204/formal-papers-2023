module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Aycock, "Euler and the
   Duplication Formula for the Gamma-Function", arXiv:2307.12043 (v1),
   https://arxiv.org/abs/2307.12043v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Euler's Generalized Gamma Functions and Asymptotic Constants

Definitions and foundational algebraic identities for Euler's generalized Gamma function
$\Gamma_E$, the auxiliary functions $\Delta$ and $\Theta$, and their asymptotic constants
$A, B, C, k$ from Alexander Aycock's note *Euler and the Duplication Formula for the
Gamma-Function* (`arXiv:2307.12043v1`).

## Main declarations

- `Papers.arxiv_2307_12043.gamma_real_eq_integral`, `gamma_complex_eq_integral`: integral
  representation of Euler's $\Gamma$-function on the right half-plane.
- `Papers.arxiv_2307_12043.gammaEulerNat`, `gammaEuler`: discrete product and real continuation
  of Euler's generalized Gamma function $\Gamma_E(x)$ for parameters $a, b > 0$.
- `Papers.arxiv_2307_12043.deltaEulerNat`, `thetaEulerNat`, `deltaEuler`, `thetaEuler`:
  discrete products and real continuations of Euler's auxiliary functions $\Delta(x)$ and
  $\Theta(x)$, together with the product splitting $\Delta(n)\Theta(n) = \Gamma_E(2n)$ and the
  half-step shift identity $\Delta(x + 1/2) = k \Theta(x)$.
- `Papers.arxiv_2307_12043.constA`, `constB`, `constC`, `constK`: asymptotic constants
  associated with $\Gamma_E$, $\Delta$, and $\Theta$ via the Euler--Maclaurin expansion.

## Source correspondence

- `gamma_real_eq_integral`, `gamma_complex_eq_integral`: Section 1, `eq: Gamma Function`.
- `gammaEulerNat`: Section 1, `eq: Gamma General`.
- `gammaEuler`, `gammaEuler_natCast`: Section 1, `eq: General Gamma via Gamma`.
- `constA`: Section 1, `eq: Constant A`.
- `deltaEulerNat`, `thetaEulerNat`, `deltaEuler`, `thetaEuler`: Section 2.1,
  `eq: Euler's other Functions`, and Section 3.1.
- `constB`, `constC`, `constK`: Section 2.2--2.3, `eq: Delta`,
  `eq: Relation among the Constants B`, Section 3.1 `eq: Value k`, and Section 3.2
  `eq: Constant B`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12043

open Finset

/-! ### Euler's Gamma function integral representation -/

/-- Integral representation of the real Gamma function for positive arguments. -/
theorem gamma_real_eq_integral {x : ℝ} (hx : 0 < x) :
    Real.Gamma x = ∫ t in Set.Ioi 0, Real.exp (-t) * t ^ (x - 1) :=
  Real.Gamma_eq_integral hx

/-- Integral representation of the complex Gamma function on the open right half-plane. -/
theorem gamma_complex_eq_integral {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = Complex.GammaIntegral s :=
  Complex.Gamma_eq_integral hs

/-! ### Euler's generalized Gamma function $\Gamma_E$ -/

/-- Finite product definition of Euler's generalized Gamma function $\Gamma_E(n)$ at a natural
number $n$, given by $\prod_{j=0}^{n-1} (a + j b)$ for parameters $a, b \in \mathbb{R}$. -/
noncomputable def gammaEulerNat (a b : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (a + j * b)

/-- Unfolding lemma for `gammaEulerNat`. -/
theorem gammaEulerNat_def (a b : ℝ) (n : ℕ) :
    gammaEulerNat a b n = ∏ j ∈ Finset.range n, (a + j * b) := by
  rfl

@[simp]
theorem gammaEulerNat_zero (a b : ℝ) : gammaEulerNat a b 0 = 1 := by
  simp [gammaEulerNat_def]

@[simp]
theorem gammaEulerNat_succ (a b : ℝ) (n : ℕ) :
    gammaEulerNat a b (n + 1) = gammaEulerNat a b n * (a + n * b) := by
  simp [gammaEulerNat_def, Finset.prod_range_succ]

/-- Real continuation of Euler's generalized Gamma function
$\Gamma_E(x) = \frac{b^x}{\Gamma(a/b)} \Gamma(x + a/b)$ for $a, b > 0$ and $x \in \mathbb{R}$. -/
noncomputable def gammaEuler (a b x : ℝ) : ℝ :=
  b ^ x / Real.Gamma (a / b) * Real.Gamma (x + a / b)

/-- Unfolding lemma for `gammaEuler`. -/
theorem gammaEuler_def (a b x : ℝ) :
    gammaEuler a b x = b ^ x / Real.Gamma (a / b) * Real.Gamma (x + a / b) := by
  rfl

@[simp]
theorem gammaEuler_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaEuler a b 0 = 1 := by
  have hab : 0 < a / b := div_pos ha hb
  have hgam : Real.Gamma (a / b) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
  simp [gammaEuler_def, hgam]

/-- One-step recurrence $\Gamma_E(x + 1) = (a + x b) \Gamma_E(x)$ for $x + a/b \neq 0$. -/
theorem gammaEuler_add_one {a b x : ℝ} (hb : 0 < b) (hx : x + a / b ≠ 0) :
    gammaEuler a b (x + 1) = (a + x * b) * gammaEuler a b x := by
  rw [gammaEuler_def, gammaEuler_def, Real.rpow_add hb, Real.rpow_one]
  have hshift : x + 1 + a / b = (x + a / b) + 1 := by ring
  rw [hshift, Real.Gamma_add_one hx]
  have hmul : b * (x + a / b) = a + x * b := by
    field_simp [hb.ne']
    ring
  calc
    b ^ x * b / Real.Gamma (a / b) * ((x + a / b) * Real.Gamma (x + a / b))
        = (b * (x + a / b)) * (b ^ x / Real.Gamma (a / b) * Real.Gamma (x + a / b)) := by ring
    _ = (a + x * b) * (b ^ x / Real.Gamma (a / b) * Real.Gamma (x + a / b)) := by rw [hmul]

@[simp]
theorem gammaEuler_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaEuler a b 1 = a := by
  have hab : 0 + a / b ≠ 0 := by positivity
  simpa [gammaEuler_zero ha hb] using gammaEuler_add_one (x := 0) hb hab

/-- Positivity of $\Gamma_E(x)$ for $a, b > 0$ and $x > -a/b$. -/
theorem gammaEuler_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x + a / b) :
    0 < gammaEuler a b x := by
  rw [gammaEuler_def]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hb x) (Real.Gamma_pos_of_pos (div_pos ha hb)))
    (Real.Gamma_pos_of_pos hx)

/-- Agreement of the analytic formula for $\Gamma_E(n)$ with the finite product
$\prod_{j=0}^{n-1} (a + j b)$ at every natural number $n$ for $a, b > 0$. -/
theorem gammaEuler_natCast {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    gammaEuler a b n = gammaEulerNat a b n := by
  have hab : 0 < a / b := div_pos ha hb
  have hgam : Real.Gamma (a / b) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
  have hconst : ∏ _j ∈ Finset.range n, b = b ^ n := by simp
  have hprod : gammaEulerNat a b n = b ^ n * ∏ j ∈ Finset.range n, (a / b + j) := by
    rw [gammaEulerNat_def, ← hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hb.ne']
  rw [gammaEuler_def, Real.rpow_natCast, hprod]
  have hpoch := Real.prod_range_add_mul_Gamma hab n
  have hcomm : (n : ℝ) + a / b = a / b + n := add_comm _ _
  rw [hcomm, ← hpoch]
  field_simp [hgam]

/-! ### Euler's auxiliary functions $\Delta$ and $\Theta$ -/

/-- Finite product definition of Euler's auxiliary function $\Delta(n)$ at $n \in \mathbb{N}$,
given by $\prod_{j=0}^{n-1} (a + 2 j b)$. -/
noncomputable def deltaEulerNat (a b : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (a + 2 * j * b)

/-- Finite product definition of Euler's auxiliary function $\Theta(n)$ at $n \in \mathbb{N}$,
given by $\prod_{j=0}^{n-1} (a + (2 j + 1) b)$. -/
noncomputable def thetaEulerNat (a b : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (a + (2 * j + 1) * b)

/-- Unfolding lemma for `deltaEulerNat`. -/
theorem deltaEulerNat_def (a b : ℝ) (n : ℕ) :
    deltaEulerNat a b n = ∏ j ∈ Finset.range n, (a + 2 * j * b) := by
  rfl

/-- Unfolding lemma for `thetaEulerNat`. -/
theorem thetaEulerNat_def (a b : ℝ) (n : ℕ) :
    thetaEulerNat a b n = ∏ j ∈ Finset.range n, (a + (2 * j + 1) * b) := by
  rfl

/-- $\Delta(n)$ coincides with $\Gamma_E(n)$ under the substitution $b \mapsto 2b$. -/
theorem deltaEulerNat_eq_gammaEulerNat (a b : ℝ) (n : ℕ) :
    deltaEulerNat a b n = gammaEulerNat a (2 * b) n := by
  rw [deltaEulerNat_def, gammaEulerNat_def]
  refine Finset.prod_congr rfl fun j _ ↦ by ring

/-- $\Theta(n)$ coincides with $\Gamma_E(n)$ under the substitution $(a, b) \mapsto (a + b, 2b)$. -/
theorem thetaEulerNat_eq_gammaEulerNat (a b : ℝ) (n : ℕ) :
    thetaEulerNat a b n = gammaEulerNat (a + b) (2 * b) n := by
  rw [thetaEulerNat_def, gammaEulerNat_def]
  refine Finset.prod_congr rfl fun j _ ↦ by ring

/-- General discrete product relation $\Delta(n) \Theta(n) = \Gamma_E(2n)$ splitting even and odd
factors of $\prod_{j=0}^{2n-1} (a + j b)$. -/
theorem deltaEulerNat_mul_thetaEulerNat (a b : ℝ) (n : ℕ) :
    deltaEulerNat a b n * thetaEulerNat a b n = gammaEulerNat a b (2 * n) := by
  induction n with
  | zero =>
    simp [deltaEulerNat_def, thetaEulerNat_def]
  | succ n ih =>
    have h1 : deltaEulerNat a b (n + 1) = deltaEulerNat a b n * (a + 2 * n * b) := by
      simp [deltaEulerNat_def, Finset.prod_range_succ]
    have h2 : thetaEulerNat a b (n + 1) = thetaEulerNat a b n * (a + (2 * n + 1) * b) := by
      simp [thetaEulerNat_def, Finset.prod_range_succ]
    have h3 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [h1, h2, h3, gammaEulerNat_succ, gammaEulerNat_succ, ← ih]
    push_cast
    ring

/-- Real continuation of Euler's auxiliary function $\Delta(x) = \Gamma_E(a, 2b; x)$. -/
noncomputable def deltaEuler (a b x : ℝ) : ℝ :=
  gammaEuler a (2 * b) x

/-- Real continuation of Euler's auxiliary function $\Theta(x) = \Gamma_E(a + b, 2b; x)$. -/
noncomputable def thetaEuler (a b x : ℝ) : ℝ :=
  gammaEuler (a + b) (2 * b) x

/-- Unfolding lemma for `deltaEuler`. -/
theorem deltaEuler_def (a b x : ℝ) :
    deltaEuler a b x = gammaEuler a (2 * b) x := by
  rfl

/-- Unfolding lemma for `thetaEuler`. -/
theorem thetaEuler_def (a b x : ℝ) :
    thetaEuler a b x = gammaEuler (a + b) (2 * b) x := by
  rfl

/-- Explicit Gamma-function representation of $\Delta(x)$ obtained via $b \mapsto 2b$. -/
theorem deltaEuler_eq_rpow_mul_Gamma (a b x : ℝ) :
    deltaEuler a b x = (2 * b) ^ x / Real.Gamma (a / (2 * b)) * Real.Gamma (x + a / (2 * b)) := by
  rw [deltaEuler_def, gammaEuler_def]

/-- Explicit Gamma-function representation of $\Theta(x)$. -/
theorem thetaEuler_eq_rpow_mul_Gamma {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    thetaEuler a b x =
      (2 * b) ^ x / Real.Gamma (1 / 2 + a / (2 * b)) * Real.Gamma (x + 1 / 2 + a / (2 * b)) := by
  rw [thetaEuler_def, gammaEuler_def]
  have harg : (a + b) / (2 * b) = 1 / 2 + a / (2 * b) := by
    field_simp [hb]
    ring
  rw [harg]
  have hsum : x + (1 / 2 + a / (2 * b)) = x + 1 / 2 + a / (2 * b) := by ring
  rw [hsum]

/-- Agreement of $\Delta(n)$ with the finite product $\prod_{j=0}^{n-1} (a + 2jb)$ for
$n \in \mathbb{N}$. -/
theorem deltaEuler_natCast {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    deltaEuler a b n = deltaEulerNat a b n := by
  rw [deltaEuler_def, deltaEulerNat_eq_gammaEulerNat]
  exact gammaEuler_natCast ha (mul_pos zero_lt_two hb) n

/-- Agreement of $\Theta(n)$ with the finite product $\prod_{j=0}^{n-1} (a + (2j+1)b)$ for
$n \in \mathbb{N}$. -/
theorem thetaEuler_natCast {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    thetaEuler a b n = thetaEulerNat a b n := by
  rw [thetaEuler_def, thetaEulerNat_eq_gammaEulerNat]
  exact gammaEuler_natCast (add_pos ha hb) (mul_pos zero_lt_two hb) n

/-- Positivity of $\Delta(x)$ for $a, b > 0$ and $x > -a/(2b)$. -/
theorem deltaEuler_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x + a / (2 * b)) :
    0 < deltaEuler a b x :=
  gammaEuler_pos ha (mul_pos zero_lt_two hb) hx

/-- Positivity of $\Theta(x)$ for $a, b > 0$ and $x > -(a + b)/(2b)$. -/
theorem thetaEuler_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x + (a + b) / (2 * b)) :
    0 < thetaEuler a b x :=
  gammaEuler_pos (add_pos ha hb) (mul_pos zero_lt_two hb) hx

/-! ### Asymptotic constants $A, B, C, k$ -/

/-- Asymptotic constant $A = \frac{\sqrt{2\pi}}{\Gamma(a/b)} e^{1 - a/b} b^{1/2 - a/b}$ in
Euler's expansion of $\Gamma_E(x)$ as $x \to \infty$. -/
noncomputable def constA (a b : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) / Real.Gamma (a / b) * Real.exp (1 - a / b) * b ^ (1 / 2 - a / b)

/-- Asymptotic constant $B$ in Euler's expansion of $\Delta(x)$ as $x \to \infty$, obtained from $A$
under the substitution $b \mapsto 2b$. -/
noncomputable def constB (a b : ℝ) : ℝ :=
  constA a (2 * b)

/-- Asymptotic constant $C$ in Euler's expansion of $\Theta(x)$ as $x \to \infty$, obtained from $A$
under the substitution $(a, b) \mapsto (a + b, 2b)$. -/
noncomputable def constC (a b : ℝ) : ℝ :=
  constA (a + b) (2 * b)

/-- Constant $k = \Delta(1/2)$ relating the asymptotic expansions of $\Delta$ and $\Theta$. -/
noncomputable def constK (a b : ℝ) : ℝ :=
  deltaEuler a b (1 / 2)

/-- Unfolding lemma for `constA`. -/
theorem constA_def (a b : ℝ) :
    constA a b =
      Real.sqrt (2 * Real.pi) / Real.Gamma (a / b) * Real.exp (1 - a / b) *
        b ^ (1 / 2 - a / b) := by
  rfl

/-- Unfolding lemma for `constB`. -/
theorem constB_def (a b : ℝ) :
    constB a b = constA a (2 * b) := by
  rfl

/-- Unfolding lemma for `constC`. -/
theorem constC_def (a b : ℝ) :
    constC a b = constA (a + b) (2 * b) := by
  rfl

/-- Unfolding lemma for `constK`. -/
theorem constK_def (a b : ℝ) :
    constK a b = deltaEuler a b (1 / 2) := by
  rfl

/-- Explicit formula for $B$ under $b \mapsto 2b$. -/
theorem constB_eq_formula (a b : ℝ) :
    constB a b =
      Real.sqrt (2 * Real.pi) / Real.Gamma (a / (2 * b)) * (2 * b) ^ (1 / 2 - a / (2 * b)) *
        Real.exp (1 - a / (2 * b)) := by
  rw [constB_def, constA_def]
  ring

/-- Explicit formula for $C$ under $(a, b) \mapsto (a + b, 2b)$. -/
theorem constC_eq_formula {a b : ℝ} (hb : b ≠ 0) :
    constC a b =
      Real.sqrt (2 * Real.pi) / Real.Gamma (1 / 2 + a / (2 * b)) *
        (2 * b) ^ (-(a / (2 * b))) * Real.exp (1 / 2 - a / (2 * b)) := by
  rw [constC_def, constA_def]
  have harg : (a + b) / (2 * b) = 1 / 2 + a / (2 * b) := by
    field_simp [hb]
    ring
  rw [harg]
  have he1 : 1 - (1 / 2 + a / (2 * b)) = 1 / 2 - a / (2 * b) := by ring
  have he2 : 1 / 2 - (1 / 2 + a / (2 * b)) = -(a / (2 * b)) := by ring
  rw [he1, he2]
  ring

/-- Evaluation of $k = \Delta(1/2) = \frac{(2b)^{1/2}}{\Gamma(a/(2b))} \Gamma(1/2 + a/(2b))$. -/
theorem constK_eq_formula (a b : ℝ) :
    constK a b =
      (2 * b) ^ ((1 : ℝ) / 2) / Real.Gamma (a / (2 * b)) * Real.Gamma (1 / 2 + a / (2 * b)) := by
  rw [constK_def, deltaEuler_eq_rpow_mul_Gamma]

/-- Positivity of $A$ for $a, b > 0$. -/
theorem constA_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < constA a b := by
  rw [constA_def]
  exact mul_pos
    (mul_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.Gamma_pos_of_pos (div_pos ha hb)))
      (Real.exp_pos _))
    (Real.rpow_pos_of_pos hb _)

/-- Positivity of $B$ for $a, b > 0$. -/
theorem constB_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < constB a b :=
  constA_pos ha (mul_pos zero_lt_two hb)

/-- Positivity of $C$ for $a, b > 0$. -/
theorem constC_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < constC a b :=
  constA_pos (add_pos ha hb) (mul_pos zero_lt_two hb)

/-- Positivity of $k = \Delta(1/2)$ for $a, b > 0$. -/
theorem constK_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < constK a b := by
  rw [constK_def]
  exact deltaEuler_pos ha hb (by positivity)

/-- Half-shift functional relation $\Delta(x + 1/2) = k \cdot \Theta(x)$ for $a, b > 0$. -/
theorem deltaEuler_add_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    deltaEuler a b (x + 1 / 2) = constK a b * thetaEuler a b x := by
  have hab2 : 0 < a / (2 * b) := div_pos ha (mul_pos zero_lt_two hb)
  have hgam_a2b : Real.Gamma (a / (2 * b)) ≠ 0 := (Real.Gamma_pos_of_pos hab2).ne'
  have hgam_half : Real.Gamma (1 / 2 + a / (2 * b)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [deltaEuler_eq_rpow_mul_Gamma, constK_eq_formula, thetaEuler_eq_rpow_mul_Gamma hb.ne']
  rw [Real.rpow_add (mul_pos zero_lt_two hb)]
  have harg : x + 1 / 2 + a / (2 * b) = x + (1 / 2 + a / (2 * b)) := by ring
  rw [harg]
  field_simp [hgam_a2b, hgam_half]

end Papers.arxiv_2307_12043
