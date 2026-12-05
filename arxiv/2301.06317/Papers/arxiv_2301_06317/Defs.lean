module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Core Definitions for Batir–Choi's Variant Euler Harmonic Sums

Defines the shifted Beta kernels, complex-order generalized harmonic numbers, extended harmonic
numbers, Laurent expansion coefficients, and mixed partial-derivative expressions for Batir and
Choi, *Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`), on canonical carriers
`Complex.gammaChoose`, `Complex.polygamma`, `Harmonic.genHarmonic`, `descPochhammer`, and
`riemannZeta`.

## Main declarations

* `Papers.arxiv_2301_06317.gammaChoose_natCast_eq_zero_of_lt`: vanishing of `Complex.gammaChoose`
  at natural indices `n < k`.
* `Papers.arxiv_2301_06317.genHarmonicC`, `Papers.arxiv_2301_06317.extHarmonic`: complex-order
  generalized harmonic numbers $H_n^{(s)}$ (`\eqref{GHN}`, bridged to `Harmonic.genHarmonic` on
  real inputs) and extended harmonic numbers $H_\eta^{(m)}$ (`\eqref{G-HN}`).
* `Papers.arxiv_2301_06317.psiLaurentCoeff`, `Papers.arxiv_2301_06317.cubicHarmonicCombo`,
  `Papers.arxiv_2301_06317.betaShift`, `Papers.arxiv_2301_06317.betaKernel`,
  `Papers.arxiv_2301_06317.betaMixedDeriv`, `Papers.arxiv_2301_06317.betaMixedDerivShift`,
  `Papers.arxiv_2301_06317.quadZetaPsi`, `Papers.arxiv_2301_06317.cubicZetaPsi`: auxiliary
  expressions from the preliminary Laurent expansions and main theorems.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open scoped Nat

/-! ### Generalized complex binomial bridge -/

/-- Vanishing at negative integers $k > n$ for natural upper index in `Complex.gammaChoose`. -/
theorem gammaChoose_natCast_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    Complex.gammaChoose (n : ℂ) (k : ℂ) = 0 := by
  rw [Complex.gammaChoose_natCast, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]

/-! ### Generalized harmonic numbers and Laurent coefficients -/

/-- Complex-order generalized harmonic number $H_n^{(s)} = \sum_{k=1}^n \frac{1}{k^s}$ for
$n \in \mathbb{Z}_{\ge 0}$ and $s \in \mathbb{C}$ (`\eqref{GHN}`), with $H_0^{(s)} = 0$. -/
def genHarmonicC (n : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (k : ℂ) ^ s

/-- Definitional expansion of `genHarmonicC`. -/
theorem genHarmonicC_def (n : ℕ) (s : ℂ) :
    genHarmonicC n s = ∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (k : ℂ) ^ s :=
  (rfl)

/-- At $n = 0$, $H_0^{(s)} = 0$. -/
@[simp, grind =]
theorem genHarmonicC_zero_left (s : ℂ) : genHarmonicC 0 s = 0 := by
  simp [genHarmonicC_def]

/-- Step recurrence $H_{n+1}^{(s)} = H_n^{(s)} + (n + 1)^{-s}$. -/
theorem genHarmonicC_succ (n : ℕ) (s : ℂ) :
    genHarmonicC (n + 1) s = genHarmonicC n s + (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s := by
  rw [genHarmonicC_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← genHarmonicC_def]

/-- Bridge to Mathlib's rational `harmonic` numbers at $s = 1$. -/
@[simp, grind =]
theorem genHarmonicC_one_right (n : ℕ) : genHarmonicC n 1 = (harmonic n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genHarmonicC_succ, ih, harmonic_succ]
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Complex.cpow_one, one_div]

/-- Bridge to canonical `Harmonic.genHarmonic` on real orders $x \in \mathbb{R}$. -/
@[grind =]
theorem genHarmonicC_ofReal (n : ℕ) (x : ℝ) :
    genHarmonicC n (x : ℂ) = (Harmonic.genHarmonic n x : ℂ) := by
  rw [genHarmonicC_def, Harmonic.genHarmonic_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hk_pos.le,
    Real.rpow_neg hk_pos.le, Complex.ofReal_inv, one_div]

/-- Extended harmonic number $H_\eta^{(m)}$ of order $m \ge 1$ at $\eta \in \mathbb{C} \setminus
\mathbb{Z}_{\le -1}$ (`\eqref{G-HN}`), returning `0` at $m = 0$. -/
def extHarmonic (eta : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0
  else if m = 1 then (Real.eulerMascheroniConstant : ℂ) + Complex.digamma (eta + 1)
  else riemannZeta (m : ℂ) +
    (-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ) * Complex.polygamma (m - 1) (eta + 1)

/-- Definitional expansion of `extHarmonic` for $m = 1$. -/
@[simp, grind =]
theorem extHarmonic_one (eta : ℂ) :
    extHarmonic eta 1 = (Real.eulerMascheroniConstant : ℂ) + Complex.digamma (eta + 1) := by
  simp [extHarmonic]

/-- Definitional expansion of `extHarmonic` for $m + 2$ ($m \ge 0$). -/
@[simp, grind =]
theorem extHarmonic_add_two (eta : ℂ) (m : ℕ) :
    extHarmonic eta (m + 2) = riemannZeta ((m + 2 : ℕ) : ℂ) +
      (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ) *
        Complex.polygamma (m + 1) (eta + 1) := by
  simp [extHarmonic]

/-- Laurent expansion coefficient $\alpha_n(k) = (-1)^n \zeta(n) + H_k^{(n)}$ (`\eqref{LE-psi-a}`).
-/
def psiLaurentCoeff (k n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * riemannZeta (n : ℂ) + (Harmonic.genHarmonic k (n : ℝ) : ℂ)

/-- Definitional expansion of `psiLaurentCoeff`. -/
theorem psiLaurentCoeff_def (k n : ℕ) :
    psiLaurentCoeff k n =
      (-1 : ℂ) ^ n * riemannZeta (n : ℂ) + (Harmonic.genHarmonic k (n : ℝ) : ℂ) :=
  (rfl)

/-- Cubic harmonic combination $H_r^3 + 2 H_r^{(3)} + 3 H_r H_r^{(2)}$ appearing in Theorems
`\ref{Theorem2.3}` and `\ref{Theorem2.11}`. -/
def cubicHarmonicCombo (r : ℕ) : ℂ :=
  (harmonic r : ℂ) ^ 3 + 2 * (Harmonic.genHarmonic r 3 : ℂ) +
    3 * (harmonic r : ℂ) * (Harmonic.genHarmonic r 2 : ℂ)

/-- Definitional expansion of `cubicHarmonicCombo`. -/
theorem cubicHarmonicCombo_def (r : ℕ) :
    cubicHarmonicCombo r =
      (harmonic r : ℂ) ^ 3 + 2 * (Harmonic.genHarmonic r 3 : ℂ) +
        3 * (harmonic r : ℂ) * (Harmonic.genHarmonic r 2 : ℂ) :=
  (rfl)

/-- At $r = 0$, `cubicHarmonicCombo 0 = 0`. -/
@[simp, grind =]
theorem cubicHarmonicCombo_zero : cubicHarmonicCombo 0 = 0 := by
  simp [cubicHarmonicCombo_def, Harmonic.genHarmonic_zero_left]

/-! ### Beta kernels and mixed partial derivatives -/

/-- Unshifted Gamma-ratio kernel $\frac{\Gamma(x + 1)\Gamma(z)}{\Gamma(z + x)}$. -/
def betaShift (x z : ℂ) : ℂ :=
  Complex.Gamma (x + 1) * Complex.Gamma z / Complex.Gamma (z + x)

/-- Definitional expansion of `betaShift`. -/
theorem betaShift_def (x z : ℂ) :
    betaShift x z = Complex.Gamma (x + 1) * Complex.Gamma z / Complex.Gamma (z + x) :=
  (rfl)

/-- Shifted Beta kernel $\mathrm{B}(x + 1, s) =
\frac{\Gamma(x + 1)\Gamma(s)}{\Gamma(x + s + 1)}$. -/
def betaKernel (x s : ℂ) : ℂ :=
  Complex.Gamma (x + 1) * Complex.Gamma s / Complex.Gamma (x + s + 1)

/-- Definitional expansion of `betaKernel`. -/
theorem betaKernel_def (x s : ℂ) :
    betaKernel x s = Complex.Gamma (x + 1) * Complex.Gamma s / Complex.Gamma (x + s + 1) :=
  (rfl)

/-- Relation between `betaShift` and `betaKernel`. -/
theorem betaShift_eq_betaKernel_sub_one (x z : ℂ) :
    betaShift x z = Complex.Gamma (x + 1) * Complex.Gamma z /
      Complex.Gamma (x + (z - 1) + 1) := by
  rw [betaShift_def]
  ring_nf

/-- Mixed partial derivative $\frac{\partial^r}{\partial x^r}\left\{\frac{\partial^m}{\partial z^m}
\frac{\Gamma(x + 1)\Gamma(z)}{\Gamma(z + x)}\right\}$. -/
def betaMixedDeriv (r m : ℕ) (x z : ℂ) : ℂ :=
  iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ betaShift t w) z) x

/-- Definitional expansion of `betaMixedDeriv`. -/
theorem betaMixedDeriv_def (r m : ℕ) (x z : ℂ) :
    betaMixedDeriv r m x z =
      iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ betaShift t w) z) x :=
  (rfl)

/-- Mixed partial derivative $\frac{\partial^r}{\partial x^r}\left\{\frac{\partial^m}{\partial s^m}
\frac{\Gamma(x + 1)\Gamma(s)}{\Gamma(x + s + 1)}\right\}$. -/
def betaMixedDerivShift (r m : ℕ) (x s : ℂ) : ℂ :=
  iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ betaKernel t w) s) x

/-- Definitional expansion of `betaMixedDerivShift`. -/
theorem betaMixedDerivShift_def (r m : ℕ) (x s : ℂ) :
    betaMixedDerivShift r m x s =
      iteratedDeriv r (fun t : ℂ ↦ iteratedDeriv m (fun w : ℂ ↦ betaKernel t w) s) x :=
  (rfl)

/-- Auxiliary function $g(z)$ from Corollary `\ref{Cor2.12}` (eq. L1117–1122). -/
def cubicZetaPsi (z : ℂ) : ℂ :=
  (-(Real.eulerMascheroniConstant : ℂ) ^ 3) -
    3 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 2 - 2 * riemannZeta 3 -
    3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) * Complex.digamma (z + 1) +
    3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 1 (z + 1) -
    Complex.polygamma 2 (z + 1) +
    3 * Complex.digamma (z + 1) * Complex.polygamma 1 (z + 1) -
    3 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma (z + 1) ^ 2 -
    Complex.digamma (z + 1) ^ 3

/-- Definitional expansion of `cubicZetaPsi`. -/
theorem cubicZetaPsi_def (z : ℂ) :
    cubicZetaPsi z =
      (-(Real.eulerMascheroniConstant : ℂ) ^ 3) -
        3 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 2 - 2 * riemannZeta 3 -
        3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) * Complex.digamma (z + 1) +
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 1 (z + 1) -
        Complex.polygamma 2 (z + 1) +
        3 * Complex.digamma (z + 1) * Complex.polygamma 1 (z + 1) -
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma (z + 1) ^ 2 -
        Complex.digamma (z + 1) ^ 3 :=
  (rfl)

/-- Auxiliary function $h(z) = (\gamma + \psi(z + 1))^2 + \zeta(2) - \psi'(z + 1)$ from
Corollary `\ref{Cor2.10}` (eq. L1070). -/
def quadZetaPsi (z : ℂ) : ℂ :=
  ((Real.eulerMascheroniConstant : ℂ) + Complex.digamma (z + 1)) ^ 2 +
    riemannZeta 2 - Complex.polygamma 1 (z + 1)

/-- Definitional expansion of `quadZetaPsi`. -/
theorem quadZetaPsi_def (z : ℂ) :
    quadZetaPsi z =
      ((Real.eulerMascheroniConstant : ℂ) + Complex.digamma (z + 1)) ^ 2 +
        riemannZeta 2 - Complex.polygamma 1 (z + 1) :=
  (rfl)

/-- Expanded form of `quadZetaPsi` matching equation L1070. -/
theorem quadZetaPsi_eq (z : ℂ) :
    quadZetaPsi z =
      (Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2 +
        2 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma (z + 1) +
        Complex.digamma (z + 1) ^ 2 - Complex.polygamma 1 (z + 1) := by
  rw [quadZetaPsi_def]
  ring

end

end Papers.arxiv_2301_06317
