/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotian Dai, Zhenyun Qin, "Bell Polynomial
   Approach and Wronskian Technique to Good Boussinesq Equation", arXiv:2305.06853 (v1),
   https://arxiv.org/abs/2305.06853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Integrable.BinaryBell
public import PaperLib.Analysis.PDE.Integrable.MultiIndexBell
public import PaperLib.Analysis.PDE.Integrable.WronskianCalculus
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boussinesq Equations, Binary Bell Identities, and Bilinear Representation (`arXiv:2305.06853v1`)

Formalization of Sections 1, 2, and 3.1 of Xiaotian Dai and Zhenyun Qin, *"Bell Polynomial Approach
and Wronskian Technique to Good Boussinesq Equation"* (`arXiv:2305.06853v1`):

1. **Good and Well-Posed Boussinesq Equations (Section 1, Eqs. (1.1)–(1.2))**:
   Definitions `goodBoussinesqResidual`, `IsGoodBoussinesqSolution`,
   `wellPosedBoussinesqResidual`, `IsWellPosedBoussinesqSolution`, and the exact scaling equivalence
   under `U(X, T) = u(X / √3, T / √3)`.
2. **Multidimensional Bell, Binary Bell, $P$-Polynomials, and Hirota $D$-Operators (Section 2,
   Definitions 2.1–2.2, Propositions 2.3–2.5)**:
   Exponential Bell identity, Hirota–Bell logarithmic identity, diagonal $P$-polynomial
   specialization, $P$–$Y$ binomial convolution decomposition (for all multi-indices), and the
   Hopf–Cole logarithmic linearization identity, plus 2D low-order expansions.
3. **Bilinear Representation of the Good Boussinesq Equation (Section 3.1, Eqs. (3.1)–(3.6))**:
   Homogeneous balance (`m = 2`), potential reduction `u = q_{xx}`, $P$-polynomial equation
   `P_{2t}(q) - P_{2x}(q) + (1/3) P_{4x}(q) = 0`, Hirota bilinear operator
   `(D_t^2 - D_x^2 + (1/3) D_x^4) F · G`, explicit derivative expansion, and the theorem that
   `u = 2 (ln F)_{xx}` solves the Good Boussinesq equation whenever `F > 0` solves the bilinear
   equation.

## Main declarations

* `Papers.arxiv_2305_06853.goodBoussinesqResidual`,
  `Papers.arxiv_2305_06853.IsGoodBoussinesqSolution`,
  `Papers.arxiv_2305_06853.wellPosedBoussinesqResidual`,
  `Papers.arxiv_2305_06853.IsWellPosedBoussinesqSolution`,
  `Papers.arxiv_2305_06853.isWellPosedBoussinesqSolution_iff_isGoodBoussinesqSolution`.
* `Papers.arxiv_2305_06853.prop203_hirota_binaryBell`,
  `Papers.arxiv_2305_06853.prop203_diagonal_pBell`,
  `Papers.arxiv_2305_06853.prop204_binaryBell_add_pBell_multiBell`,
  `Papers.arxiv_2305_06853.prop204_hirota_div_eq_sum`,
  `Papers.arxiv_2305_06853.prop205_hopfCole`.
* `Papers.arxiv_2305_06853.homogBalance_eq`,
  `Papers.arxiv_2305_06853.potentialBoussinesqResidual`,
  `Papers.arxiv_2305_06853.goodBoussinesq_of_potential`,
  `Papers.arxiv_2305_06853.potentialBoussinesq_eq_pBell2D`,
  `Papers.arxiv_2305_06853.bilinearBoussinesqOp`,
  `Papers.arxiv_2305_06853.bilinearBoussinesqOp_self_eq`,
  `Papers.arxiv_2305_06853.isGoodBoussinesqSolution_of_bilinear`.

## Source correspondence

* `main.tex` (`arXiv:2305.06853v1`), Sections 1, 2, and 3.1
  (Eqs. (1.1)–(1.2), Eqs. (2.1)–(2.11), Propositions 2.3–2.5, Eqs. (3.1)–(3.6)).
* Note: Proposition 2.4 holds for all multi-index weights, generalizing the paper's even-weight
  restriction.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_06853

open Filter Set TauCeti IntegrablePDE
open scoped ContDiff Topology

/-! ### 1. Space-Time Calculus Helpers on `ℝ × ℝ` -/

section CalculusHelpers

private lemma diffAt_fst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
  (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1

private lemma diffAt_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2 :=
  (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2

/-- `partialX` preserves `ContDiff ℝ ∞` for iterated application `∂ₓ^[k] f`. -/
theorem contDiff_partialX_iterate {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (∂ₓ^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.partialX

/-- `partialT` preserves `ContDiff ℝ ∞` for iterated application `∂ₜ^[k] f`. -/
theorem contDiff_partialT_iterate {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (∂ₜ^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.partialT

/-- Linearity of `∂ₓ` with respect to addition. -/
theorem partialX_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₓ (fun q ↦ f q + g q) p = ∂ₓ f p + ∂ₓ g p := by
  rw [partialX_def, partialX_def, partialX_def]
  exact deriv_add (diffAt_fst hf p) (diffAt_fst hg p)

/-- Linearity of `∂ₓ` with respect to subtraction. -/
theorem partialX_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₓ (fun q ↦ f q - g q) p = ∂ₓ f p - ∂ₓ g p := by
  rw [partialX_def, partialX_def, partialX_def]
  exact deriv_sub (diffAt_fst hf p) (diffAt_fst hg p)

/-- Linearity of `∂ₓ` with respect to constant scalar multiplication. -/
theorem partialX_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₓ (fun q ↦ c * f q) p = c * ∂ₓ f p := by
  rw [partialX_def, partialX_def]
  exact deriv_const_mul c (diffAt_fst hf p)

private lemma partialX_neg {f : ℝ × ℝ → ℝ} (p : ℝ × ℝ) :
    ∂ₓ (fun q ↦ -f q) p = -∂ₓ f p := by
  rw [partialX_def, partialX_def]; exact deriv.neg

private lemma partialX_div_const {f : ℝ × ℝ → ℝ} (c : ℝ) (p : ℝ × ℝ) :
    ∂ₓ (fun q ↦ f q / c) p = ∂ₓ f p / c := by
  rw [partialX_def, partialX_def, deriv_div_const]

/-- Power rule `∂ₓ (f ^ 2) = 2 * f * ∂ₓ f`. -/
theorem partialX_sq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₓ (fun q ↦ (f q) ^ 2) p = 2 * f p * ∂ₓ f p := by
  rw [partialX_def, partialX_def]
  have hd : HasDerivAt (fun x ↦ f (x, p.2) ^ 2)
      (2 * f (p.1, p.2) ^ 1 * deriv (fun x ↦ f (x, p.2)) p.1) p.1 :=
    (diffAt_fst hf p).hasDerivAt.pow 2
  rw [hd.deriv]; ring

/-- Linearity of `∂ₜ` with respect to addition. -/
theorem partialT_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₜ (fun q ↦ f q + g q) p = ∂ₜ f p + ∂ₜ g p := by
  rw [partialT_def, partialT_def, partialT_def]
  exact deriv_add (diffAt_snd hf p) (diffAt_snd hg p)

/-- Linearity of `∂ₜ` with respect to subtraction. -/
theorem partialT_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₜ (fun q ↦ f q - g q) p = ∂ₜ f p - ∂ₜ g p := by
  rw [partialT_def, partialT_def, partialT_def]
  exact deriv_sub (diffAt_snd hf p) (diffAt_snd hg p)

/-- Linearity of `∂ₜ` with respect to constant scalar multiplication. -/
theorem partialT_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₜ (fun q ↦ c * f q) p = c * ∂ₜ f p := by
  rw [partialT_def, partialT_def]
  exact deriv_const_mul c (diffAt_snd hf p)

private lemma partialT_neg {f : ℝ × ℝ → ℝ} (p : ℝ × ℝ) :
    ∂ₜ (fun q ↦ -f q) p = -∂ₜ f p := by
  rw [partialT_def, partialT_def]; exact deriv.neg

private lemma partialT_div_const {f : ℝ × ℝ → ℝ} (c : ℝ) (p : ℝ × ℝ) :
    ∂ₜ (fun q ↦ f q / c) p = ∂ₜ f p / c := by
  rw [partialT_def, partialT_def, deriv_div_const]

/-- Power rule `∂ₜ (f ^ 2) = 2 * f * ∂ₜ f`. -/
theorem partialT_sq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₜ (fun q ↦ (f q) ^ 2) p = 2 * f p * ∂ₜ f p := by
  rw [partialT_def, partialT_def]
  have hd : HasDerivAt (fun t ↦ f (p.1, t) ^ 2)
      (2 * f (p.1, p.2) ^ 1 * deriv (fun t ↦ f (p.1, t)) p.2) p.2 :=
    (diffAt_snd hf p).hasDerivAt.pow 2
  rw [hd.deriv]; ring

/-- Iterated spatial derivative distributes over addition. -/
theorem partialX_iterate_add (k : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∂ₓ^[k] (fun q ↦ f q + g q) = fun q ↦ ∂ₓ^[k] f q + ∂ₓ^[k] g q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, partialX_add (contDiff_partialX_iterate hf k) (contDiff_partialX_iterate hg k)]

/-- Iterated spatial derivative distributes over subtraction. -/
theorem partialX_iterate_sub (k : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∂ₓ^[k] (fun q ↦ f q - g q) = fun q ↦ ∂ₓ^[k] f q - ∂ₓ^[k] g q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, partialX_sub (contDiff_partialX_iterate hf k) (contDiff_partialX_iterate hg k)]

/-- Iterated spatial derivative commutes with constant multiplication. -/
theorem partialX_iterate_const_mul (k : ℕ) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∂ₓ^[k] (fun q ↦ c * f q) = fun q ↦ c * ∂ₓ^[k] f q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      partialX_const_mul c (contDiff_partialX_iterate hf k)]

/-- Iterated temporal derivative distributes over addition. -/
theorem partialT_iterate_add (k : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∂ₜ^[k] (fun q ↦ f q + g q) = fun q ↦ ∂ₜ^[k] f q + ∂ₜ^[k] g q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, partialT_add (contDiff_partialT_iterate hf k) (contDiff_partialT_iterate hg k)]

/-- Iterated temporal derivative distributes over subtraction. -/
theorem partialT_iterate_sub (k : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∂ₜ^[k] (fun q ↦ f q - g q) = fun q ↦ ∂ₜ^[k] f q - ∂ₜ^[k] g q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, partialT_sub (contDiff_partialT_iterate hf k) (contDiff_partialT_iterate hg k)]

/-- Iterated temporal derivative commutes with constant multiplication. -/
theorem partialT_iterate_const_mul (k : ℕ) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∂ₜ^[k] (fun q ↦ c * f q) = fun q ↦ c * ∂ₜ^[k] f q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      partialT_const_mul c (contDiff_partialT_iterate hf k)]

/-- Schwarz symmetry `∂ₜ (∂ₓ^[m] f) p = ∂ₓ^[m] (∂ₜ f) p` for smooth functions `f : ℝ × ℝ → ℝ`. -/
theorem partialT_partialX_iterate_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (p : ℝ × ℝ) : ∂ₜ (∂ₓ^[m] f) p = ∂ₓ^[m] (∂ₜ f) p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      ← partialX_partialT_comm ((contDiff_partialX_iterate hf m).of_le (by simp)) p,
      Function.iterate_succ_apply']
    have hfun : ∂ₜ (∂ₓ^[m] f) = ∂ₓ^[m] (∂ₜ f) := funext fun q ↦ ih q
    rw [hfun]

/-- Schwarz symmetry `∂ₜ^[k] (∂ₓ^[m] f) p = ∂ₓ^[m] (∂ₜ^[k] f) p` for smooth functions. -/
theorem partialT_iterate_partialX_iterate_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k m : ℕ) (p : ℝ × ℝ) : ∂ₜ^[k] (∂ₓ^[m] f) p = ∂ₓ^[m] (∂ₜ^[k] f) p := by
  induction k generalizing f p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : ∂ₜ (∂ₓ^[m] f) = ∂ₓ^[m] (∂ₜ f) :=
      funext fun q ↦ partialT_partialX_iterate_comm hf m q
    rw [hfun]
    exact ih hf.partialT p

/-- Spatial derivative of an affine exponential `exp (a * x + b * t + c)`. -/
theorem partialX_exp_affine (a b c : ℝ) (p : ℝ × ℝ) :
    ∂ₓ (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c)) p =
      a * Real.exp (a * p.1 + b * p.2 + c) := by
  rw [partialX_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ a * x + b * p.2 + c) a p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul a).add_const (b * p.2 + c)
  simpa [mul_comm] using h1.exp.deriv

/-- Temporal derivative of an affine exponential `exp (a * x + b * t + c)`. -/
theorem partialT_exp_affine (a b c : ℝ) (p : ℝ × ℝ) :
    ∂ₜ (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c)) p =
      b * Real.exp (a * p.1 + b * p.2 + c) := by
  rw [partialT_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ a * p.1 + b * t + c) b p.2 := by
    simpa using (((hasDerivAt_id p.2).const_mul b).const_add (a * p.1)).add_const c
  simpa [mul_comm] using h1.exp.deriv

/-- Composition with `Real.log` preserves smoothness on strictly positive smooth functions. -/
theorem contDiff_log_of_pos {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ p, 0 < f p) :
    ContDiff ℝ ∞ (fun p ↦ Real.log (f p)) := by
  rw [contDiff_iff_contDiffAt]; intro p
  exact (hf.contDiffAt).log (hpos p).ne'

/-- Spatial logarithmic derivative `∂ₓ (log ∘ f) = ∂ₓ f / f` for smooth `f > 0`. -/
theorem partialX_log_of_pos {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ p, 0 < f p)
    (p : ℝ × ℝ) : ∂ₓ (fun q ↦ Real.log (f q)) p = ∂ₓ f p / f p := by
  rw [partialX_def, partialX_def]
  exact ((diffAt_fst hf p).hasDerivAt.log (hpos p).ne').deriv

/-- Temporal logarithmic derivative `∂ₜ (log ∘ f) = ∂ₜ f / f` for smooth `f > 0`. -/
theorem partialT_log_of_pos {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ p, 0 < f p)
    (p : ℝ × ℝ) : ∂ₜ (fun q ↦ Real.log (f q)) p = ∂ₜ f p / f p := by
  rw [partialT_def, partialT_def]
  exact ((diffAt_snd hf p).hasDerivAt.log (hpos p).ne').deriv

/-- Second spatial logarithmic derivative
`∂ₓ² (log ∘ f) = (f * ∂ₓ² f - (∂ₓ f)²) / f²` for smooth `f > 0`. -/
theorem partialX_two_log_of_pos {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ p, 0 < f p)
    (p : ℝ × ℝ) :
    ∂ₓ^[2] (fun q ↦ Real.log (f q)) p =
      (f p * ∂ₓ^[2] f p - (∂ₓ f p) ^ 2) / (f p) ^ 2 := by
  have hfun : ∂ₓ (fun q ↦ Real.log (f q)) = fun q ↦ ∂ₓ f q / f q :=
    funext fun q ↦ partialX_log_of_pos hf hpos q
  rw [Function.iterate_succ_apply', Function.iterate_one, hfun, partialX_def]
  have hd : HasDerivAt (fun x ↦ ∂ₓ f (x, p.2) / f (x, p.2))
      ((deriv (fun x ↦ ∂ₓ f (x, p.2)) p.1 * f (p.1, p.2) -
        ∂ₓ f (p.1, p.2) * deriv (fun x ↦ f (x, p.2)) p.1) / f (p.1, p.2) ^ 2) p.1 :=
    (diffAt_fst hf.partialX p).hasDerivAt.div (diffAt_fst hf p).hasDerivAt (hpos p).ne'
  rw [hd.deriv]
  have h2 : deriv (fun x ↦ ∂ₓ f (x, p.2)) p.1 = ∂ₓ^[2] f p := rfl
  have h1 : deriv (fun x ↦ f (x, p.2)) p.1 = ∂ₓ f p := rfl
  rw [h2, h1]; ring

end CalculusHelpers

/-! ### 2. Good Boussinesq and Well-Posed Boussinesq Equations (Section 1) -/

section BoussinesqEquations

/-- Differential residual of the Good Boussinesq equation:
`u_{tt} - u_{xx} + (u^2)_{xx} + (1 / 3) u_{xxxx}`. -/
def goodBoussinesqResidual (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∂ₜ^[2] u p - ∂ₓ^[2] u p + ∂ₓ^[2] (fun q ↦ (u q) ^ 2) p + (1 / 3 : ℝ) * ∂ₓ^[4] u p

/-- Definitional formula for `goodBoussinesqResidual`. -/
theorem goodBoussinesqResidual_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    goodBoussinesqResidual u p =
      ∂ₜ^[2] u p - ∂ₓ^[2] u p + ∂ₓ^[2] (fun q ↦ (u q) ^ 2) p + (1 / 3 : ℝ) * ∂ₓ^[4] u p := rfl

/-- Expanded product-rule form of `goodBoussinesqResidual u p`:
`u_{tt} - u_{xx} + 2 u_x^2 + 2 u u_{xx} + (1 / 3) u_{xxxx}`. -/
theorem goodBoussinesqResidual_eq {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    goodBoussinesqResidual u p =
      ∂ₜ^[2] u p - ∂ₓ^[2] u p + 2 * (∂ₓ u p) ^ 2 + 2 * u p * ∂ₓ^[2] u p +
        (1 / 3 : ℝ) * ∂ₓ^[4] u p := by
  have hsq : ∂ₓ^[2] (fun q ↦ (u q) ^ 2) p = 2 * (∂ₓ u p) ^ 2 + 2 * u p * ∂ₓ^[2] u p := by
    have h1 : ∂ₓ (fun q ↦ (u q) ^ 2) = fun q ↦ 2 * (u q * ∂ₓ u q) := by
      ext q; rw [partialX_sq hu q]; ring
    rw [Function.iterate_succ_apply', Function.iterate_one, h1,
      partialX_const_mul 2 (hu.mul hu.partialX), partialX_def]
    have hd : HasDerivAt (fun x ↦ u (x, p.2) * ∂ₓ u (x, p.2))
        (deriv (fun x ↦ u (x, p.2)) p.1 * ∂ₓ u (p.1, p.2) +
          u (p.1, p.2) * deriv (fun x ↦ ∂ₓ u (x, p.2)) p.1) p.1 :=
      (diffAt_fst hu p).hasDerivAt.mul (diffAt_fst hu.partialX p).hasDerivAt
    rw [hd.deriv]
    have hx : deriv (fun x ↦ u (x, p.2)) p.1 = ∂ₓ u p := rfl
    have hxx : deriv (fun x ↦ ∂ₓ u (x, p.2)) p.1 = ∂ₓ^[2] u p := rfl
    rw [hx, hxx]; ring
  rw [goodBoussinesqResidual_def, hsq]; ring

/-- Predicate asserting that a smooth function `u : ℝ × ℝ → ℝ` solves the Good Boussinesq
equation everywhere on `ℝ × ℝ`. -/
def IsGoodBoussinesqSolution (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ p : ℝ × ℝ, goodBoussinesqResidual u p = 0

/-- Definitional characterization of `IsGoodBoussinesqSolution`. -/
theorem isGoodBoussinesqSolution_def (u : ℝ × ℝ → ℝ) :
    IsGoodBoussinesqSolution u ↔ ContDiff ℝ ∞ u ∧ ∀ p : ℝ × ℝ, goodBoussinesqResidual u p = 0 :=
  Iff.rfl

/-- Differential residual of the well-posed Boussinesq equation:
`U_{TT} - U_{XX} + U_{XXXX} + (U^2)_{XX}`. -/
def wellPosedBoussinesqResidual (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∂ₜ^[2] U p - ∂ₓ^[2] U p + ∂ₓ^[4] U p + ∂ₓ^[2] (fun q ↦ (U q) ^ 2) p

/-- Definitional formula for `wellPosedBoussinesqResidual`. -/
theorem wellPosedBoussinesqResidual_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wellPosedBoussinesqResidual U p =
      ∂ₜ^[2] U p - ∂ₓ^[2] U p + ∂ₓ^[4] U p + ∂ₓ^[2] (fun q ↦ (U q) ^ 2) p := rfl

/-- Predicate asserting that a smooth function `U : ℝ × ℝ → ℝ` solves the well-posed Boussinesq
equation everywhere on `ℝ × ℝ`. -/
def IsWellPosedBoussinesqSolution (U : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ U ∧ ∀ p : ℝ × ℝ, wellPosedBoussinesqResidual U p = 0

/-- Definitional characterization of `IsWellPosedBoussinesqSolution`. -/
theorem isWellPosedBoussinesqSolution_def (U : ℝ × ℝ → ℝ) :
    IsWellPosedBoussinesqSolution U ↔
      ContDiff ℝ ∞ U ∧ ∀ p : ℝ × ℝ, wellPosedBoussinesqResidual U p = 0 := Iff.rfl

private lemma partialX_rescale (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₓ (fun q : ℝ × ℝ ↦ f (c * q.1, c * q.2)) p = c * ∂ₓ f (c * p.1, c * p.2) := by
  rw [partialX_def, partialX_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c p.1 := by simpa using (hasDerivAt_id p.1).const_mul c
  have h2 : HasDerivAt (fun y : ℝ ↦ f (y, c * p.2))
      (deriv (fun y : ℝ ↦ f (y, c * p.2)) (c * p.1)) (c * p.1) :=
    (diffAt_fst hf (c * p.1, c * p.2)).hasDerivAt
  simpa [Function.comp_def, mul_comm] using (h2.comp p.1 h1).deriv

private lemma partialT_rescale (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₜ (fun q : ℝ × ℝ ↦ f (c * q.1, c * q.2)) p = c * ∂ₜ f (c * p.1, c * p.2) := by
  rw [partialT_def, partialT_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c p.2 := by simpa using (hasDerivAt_id p.2).const_mul c
  have h2 : HasDerivAt (fun y : ℝ ↦ f (c * p.1, y))
      (deriv (fun y : ℝ ↦ f (c * p.1, y)) (c * p.2)) (c * p.2) :=
    (diffAt_snd hf (c * p.1, c * p.2)).hasDerivAt
  simpa [Function.comp_def, mul_comm] using (h2.comp p.2 h1).deriv

private lemma partialX_iterate_rescale (k : ℕ) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₓ^[k] (fun q : ℝ × ℝ ↦ f (c * q.1, c * q.2)) p =
      c ^ k * ∂ₓ^[k] f (c * p.1, c * p.2) := by
  induction k generalizing f p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : ∂ₓ (fun q : ℝ × ℝ ↦ f (c * q.1, c * q.2)) =
        fun q : ℝ × ℝ ↦ c * ∂ₓ f (c * q.1, c * q.2) :=
      funext fun q ↦ partialX_rescale c hf q
    have hcomp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ ∂ₓ f (c * q.1, c * q.2)) :=
      hf.partialX.comp
        ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    rw [hfun, partialX_iterate_const_mul k c hcomp]
    dsimp only
    rw [ih hf.partialX]; ring

private lemma partialT_iterate_rescale (k : ℕ) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    ∂ₜ^[k] (fun q : ℝ × ℝ ↦ f (c * q.1, c * q.2)) p =
      c ^ k * ∂ₜ^[k] f (c * p.1, c * p.2) := by
  induction k generalizing f p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : ∂ₜ (fun q : ℝ × ℝ ↦ f (c * q.1, c * q.2)) =
        fun q : ℝ × ℝ ↦ c * ∂ₜ f (c * q.1, c * q.2) :=
      funext fun q ↦ partialT_rescale c hf q
    have hcomp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ ∂ₜ f (c * q.1, c * q.2)) :=
      hf.partialT.comp
        ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    rw [hfun, partialT_iterate_const_mul k c hcomp]
    dsimp only
    rw [ih hf.partialT]; ring

/-- Scaling identity relating the well-posed Boussinesq residual of
`U(X, T) = u(X / √3, T / √3)` to `(1 / 3)` times the Good Boussinesq residual
of `u`. -/
theorem wellPosedBoussinesqResidual_rescaled {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) :
    wellPosedBoussinesqResidual (fun q : ℝ × ℝ ↦ u (q.1 / Real.sqrt 3, q.2 / Real.sqrt 3)) p =
      (1 / 3 : ℝ) * goodBoussinesqResidual u (p.1 / Real.sqrt 3, p.2 / Real.sqrt 3) := by
  set c : ℝ := (Real.sqrt 3)⁻¹
  have hc2 : c ^ 2 = (1 / 3 : ℝ) := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc4 : c ^ 4 = (1 / 9 : ℝ) := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (1 / 3 : ℝ) ^ 2 := by rw [hc2]
      _ = 1 / 9 := by norm_num
  have hU_eq : (fun q : ℝ × ℝ ↦ u (q.1 / Real.sqrt 3, q.2 / Real.sqrt 3)) =
      fun q : ℝ × ℝ ↦ u (c * q.1, c * q.2) := by
    ext q; simp [c, div_eq_inv_mul]
  have hu2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (u q) ^ 2) := hu.pow 2
  have hU2_eq : (fun q : ℝ × ℝ ↦ u (q.1 / Real.sqrt 3, q.2 / Real.sqrt 3) ^ 2) =
      fun q : ℝ × ℝ ↦ ((fun r ↦ u r ^ 2) (c * q.1, c * q.2)) := by
    ext q; simp [c, div_eq_inv_mul]
  rw [wellPosedBoussinesqResidual_def, hU_eq, hU2_eq, partialT_iterate_rescale 2 c hu p,
    partialX_iterate_rescale 2 c hu p, partialX_iterate_rescale 4 c hu p,
    partialX_iterate_rescale 2 c hu2 p, hc2, hc4, goodBoussinesqResidual_def]
  simp only [c, div_eq_inv_mul]; ring

/-- Equivalence between the Good Boussinesq equation and the well-posed
Boussinesq equation under `U(X, T) = u(X / √3, T / √3)`. -/
theorem isWellPosedBoussinesqSolution_iff_isGoodBoussinesqSolution (u : ℝ × ℝ → ℝ) :
    IsWellPosedBoussinesqSolution (fun q : ℝ × ℝ ↦ u (q.1 / Real.sqrt 3, q.2 / Real.sqrt 3)) ↔
      IsGoodBoussinesqSolution u := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hU_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ u (q.1 / Real.sqrt 3, q.2 / Real.sqrt 3)) ↔
      ContDiff ℝ ∞ u := by
    constructor
    · intro hU
      have hu_eq : u = fun p : ℝ × ℝ ↦
          (fun q : ℝ × ℝ ↦ u (q.1 / Real.sqrt 3, q.2 / Real.sqrt 3))
            (Real.sqrt 3 * p.1, Real.sqrt 3 * p.2) := by
        ext p; simp [mul_div_cancel_left₀ _ hs3]
      rw [hu_eq]
      exact hU.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    · intro hu
      exact hu.comp ((contDiff_fst.div_const _).prodMk (contDiff_snd.div_const _))
  rw [isWellPosedBoussinesqSolution_def, isGoodBoussinesqSolution_def]
  constructor
  · rintro ⟨hU, hres⟩
    have hu : ContDiff ℝ ∞ u := hU_cd.mp hU
    refine ⟨hu, fun p ↦ ?_⟩
    have h0 := hres (Real.sqrt 3 * p.1, Real.sqrt 3 * p.2)
    rw [wellPosedBoussinesqResidual_rescaled hu] at h0
    simp only [mul_div_cancel_left₀ _ hs3] at h0
    linarith
  · rintro ⟨hu, hres⟩
    refine ⟨hU_cd.mpr hu, fun p ↦ ?_⟩
    rw [wellPosedBoussinesqResidual_rescaled hu p, hres _, mul_zero]

end BoussinesqEquations

/-! ### 3. Binary Bell Polynomials, Hirota Operators, and Hopf–Cole (Section 2) -/

section BellSectionTwo

private lemma exists_smooth_log_eventuallyEq {l : ℕ} {ψ : CoordinateSpace l → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {x : CoordinateSpace l} (hx : 0 < ψ x) :
    ∃ y : CoordinateSpace l → ℝ, ContDiff ℝ ∞ y ∧ y =ᶠ[𝓝 x] fun z ↦ Real.log (ψ z) := by
  obtain ⟨R, hR, hpos⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hψ.continuous).mem_nhds hx)
  set b : ContDiffBump x := ⟨R / 3, R / 2, by positivity, by linarith⟩
  refine ⟨fun z ↦ b z * Real.log (ψ z), ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ Metric.ball x R
    · exact b.contDiffAt.mul ((hψ.contDiffAt).log (hpos hz).ne')
    · have hout : z ∈ (Metric.closedBall x (R / 2))ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        rw [Metric.mem_ball, not_lt] at hz; linarith
      have hev : (fun w ↦ b w * Real.log (ψ w)) =ᶠ[𝓝 z] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with w hw
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hw; simp [b.zero_of_le_dist hw.le]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · filter_upwards [b.eventuallyEq_one] with z hz; simp [hz]

/-- Proposition 2.3: relation between binary Bell polynomials
and Hirota $D$-operators for smooth positive functions `F, G : CoordinateSpace l → ℝ`:
`𝒴_n(ln(F / G), ln(F G))(x) = (F(x) G(x))⁻¹ (D^n F · G)(x)`. -/
theorem prop203_hirota_binaryBell {l : ℕ} (n : Fin l → ℕ) {F G : CoordinateSpace l → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {x : CoordinateSpace l}
    (hFx : 0 < F x) (hGx : 0 < G x) :
    binaryBellFn n (fun z ↦ Real.log (F z / G z)) (fun z ↦ Real.log (F z * G z)) x =
      (F x * G x)⁻¹ * hirotaD n F G x :=
  binaryBellFn_log_eq_hirotaD_div n hF hG hFx hGx

/-- Diagonal specialization of Proposition 2.3:
for smooth `G` with `G(x) > 0`, `(G(x)^2)⁻¹ (D^n G · G)(x) = P_n(2 ln G)(x)`, which vanishes
whenever `∑ i, n i` is odd. -/
theorem prop203_diagonal_pBell {l : ℕ} (n : Fin l → ℕ) {G : CoordinateSpace l → ℝ}
    (hG : ContDiff ℝ ∞ G) {x : CoordinateSpace l} (hGx : 0 < G x) :
    (G x ^ 2)⁻¹ * hirotaD n G G x = pBellFn n (fun z ↦ 2 * Real.log (G z)) x ∧
      (Odd (∑ i, n i) → (G x ^ 2)⁻¹ * hirotaD n G G x = 0) :=
  ⟨(pBellFn_two_mul_log_eq_hirotaD_div n hG hGx).symm, fun hodd ↦ by
    rw [hirotaD_self_eq_zero_of_odd hodd G x, mul_zero]⟩

/-- Explicit 2D $P$-polynomial `P_{2t}(q) = q_{tt}` for smooth `q : ℝ × ℝ → ℝ`. -/
theorem pBell2D_0_2 {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    pBell2D 0 2 q p = ∂ₜ^[2] q p := by
  have hword : multiIndexWord ![0, 2] = ([1, 1] : List (Fin 2)) := by
    simp [multiIndexWord_def, List.finRange_succ, List.finRange_zero]
  have h1 : wordMultiIndex ([1] : List (Fin 2)) = ![0, 1] := by
    ext i; fin_cases i <;> simp
  have h2 : wordMultiIndex ([1, 1] : List (Fin 2)) = ![0, 2] := by
    ext i; fin_cases i <;> simp
  have hev : Even (∑ i : Fin 2, (![0, 2] : Fin 2 → ℕ) i) := by simp
  have hod : Odd (∑ i : Fin 2, (![0, 1] : Fin 2 → ℕ) i) := by simp
  have hjet : wordBellJet ([1, 1] : List (Fin 2))
      (fun α ↦ binaryJet (0 : (Fin 2 → ℕ) → ℝ)
        (fun β ↦ multiPartialDeriv β (q ∘ fromCoord2) (toCoord2 p)) (wordMultiIndex α)) =
      multiPartialDeriv ![0, 2] (q ∘ fromCoord2) (toCoord2 p) := by
    simp only [wordBellJet_cons, wordBellJet_nil, List.revzip, List.sublists'_cons,
      List.sublists'_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h1, h2]
    rw [binaryJet_of_even _ _ hev, binaryJet_of_odd _ _ hod]
    simp
  rw [pBell2D_def, pBellFn_def, pBellJet_def, binaryBellJet_def, multiBellJet_def, hword, hjet,
    ← iterPartialX_iterPartialT_eq_multiPartialDeriv hq 0 2 p]
  rfl

/-- Proposition 2.4: decomposition of `𝒴_n(v, v + q)(x)` into
a binomial convolution of $P$-polynomials `P_β(q)(x)` and exponential Bell polynomials
`Y_{n - β}(v)(x)` for smooth `v, q` and all multi-indices `n : Fin l → ℕ`. -/
theorem prop204_binaryBell_add_pBell_multiBell {l : ℕ} (n : Fin l → ℕ)
    {v q : CoordinateSpace l → ℝ} (hv : ContDiff ℝ ∞ v) (hq : ContDiff ℝ ∞ q)
    (x : CoordinateSpace l) :
    binaryBellFn n v (v + q) x =
      ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : ℝ) *
        pBellFn β q x * multiBellFn (n - β) v x := by
  have hjet : (fun β ↦ multiPartialDeriv β (v + q) x) =
      (fun β ↦ multiPartialDeriv β v x) + (fun β ↦ multiPartialDeriv β q x) := by
    ext β
    rw [Pi.add_apply, multiPartialDeriv_add β (hv.of_le (by simp)) (hq.of_le (by simp)),
      Pi.add_apply]
  rw [binaryBellFn_def, hjet, binaryBellJet_add_eq_sum]
  rfl

/-- Logarithmic form of Proposition 2.4: for smooth `F, G`
with `F x > 0` and `G x > 0`, setting `v = ln(F / G)` and `q = 2 ln G` expresses
`(F(x) G(x))⁻¹ (D^n F · G)(x)` as the binomial convolution of `P_β(q)(x)` and `Y_{n - β}(v)(x)`. -/
theorem prop204_hirota_div_eq_sum {l : ℕ} (n : Fin l → ℕ) {F G : CoordinateSpace l → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {x : CoordinateSpace l}
    (hFx : 0 < F x) (hGx : 0 < G x) :
    (F x * G x)⁻¹ * hirotaD n F G x =
      ∑ β ∈ Finset.Iic n, ((∏ j, (n j).choose (β j) : ℕ) : ℝ) *
        pBellFn β (fun z ↦ 2 * Real.log (G z)) x *
        multiBellFn (n - β) (fun z ↦ Real.log (F z / G z)) x := by
  obtain ⟨f, hf, hevf⟩ := exists_smooth_log_eventuallyEq hF hFx
  obtain ⟨g, hg, hevg⟩ := exists_smooth_log_eventuallyEq hG hGx
  have hFpos : ∀ᶠ z in 𝓝 x, 0 < F z := (isOpen_lt continuous_const hF.continuous).mem_nhds hFx
  have hGpos : ∀ᶠ z in 𝓝 x, 0 < G z := (isOpen_lt continuous_const hG.continuous).mem_nhds hGx
  have hdiv : (fun z ↦ Real.log (F z / G z)) =ᶠ[𝓝 x] f - g := by
    filter_upwards [hevf, hevg, hFpos, hGpos] with z hfz hgz hFz hGz
    rw [Real.log_div hFz.ne' hGz.ne', Pi.sub_apply, hfz, hgz]
  have hmul : (fun z ↦ Real.log (F z * G z)) =ᶠ[𝓝 x] (f - g) + (2 : ℝ) • g := by
    filter_upwards [hevf, hevg, hFpos, hGpos] with z hfz hgz hFz hGz
    rw [Real.log_mul hFz.ne' hGz.ne', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hfz, hgz]
    ring
  have htwo : (fun z ↦ 2 * Real.log (G z)) =ᶠ[𝓝 x] (2 : ℝ) • g := by
    filter_upwards [hevg] with z hgz
    rw [Pi.smul_apply, smul_eq_mul, hgz]
  rw [← binaryBellFn_log_eq_hirotaD_div n hF hG hFx hGx]
  have hbin : binaryBellFn n (fun z ↦ Real.log (F z / G z)) (fun z ↦ Real.log (F z * G z)) x =
      binaryBellFn n (f - g) ((f - g) + (2 : ℝ) • g) x := by
    rw [binaryBellFn_def, binaryBellFn_def]; congr 1
    · ext β; exact (hdiv.multiPartialDeriv β).eq_of_nhds
    · ext β; exact (hmul.multiPartialDeriv β).eq_of_nhds
  have hsub : (f - g : CoordinateSpace l → ℝ) = fun z ↦ f z - g z := rfl
  have h2smul : ((2 : ℝ) • g : CoordinateSpace l → ℝ) = fun z ↦ (2 : ℝ) * g z := rfl
  rw [hsub, h2smul] at hbin
  have hp204 := prop204_binaryBell_add_pBell_multiBell n (hf.sub hg)
    ((contDiff_const (c := (2 : ℝ))).mul hg) x
  rw [hbin, hp204]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hp : pBellFn β (fun z ↦ 2 * Real.log (G z)) x = pBellFn β (fun z ↦ 2 * g z) x := by
    rw [pBellFn_def, pBellFn_def]; congr 1; ext γ
    exact (htwo.multiPartialDeriv γ).eq_of_nhds
  have hm : multiBellFn (n - β) (fun z ↦ Real.log (F z / G z)) x =
      multiBellFn (n - β) (fun z ↦ f z - g z) x := by
    rw [multiBellFn_def, multiBellFn_def]; congr 1; ext γ
    exact (hdiv.multiPartialDeriv γ).eq_of_nhds
  rw [hp, hm]

/-- 2D specialization of Proposition 2.4 for smooth `v, q`
on `ℝ × ℝ`. -/
theorem binaryBell2D_add_eq_sum (m k : ℕ) {v q : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    binaryBell2D m k v (fun r ↦ v r + q r) p =
      ∑ β ∈ Finset.Iic ![m, k],
        ((∏ j, (![m, k] j).choose (β j) : ℕ) : ℝ) *
          pBell2D (β 0) (β 1) q p * multiBell2D (m - β 0) (k - β 1) v p := by
  have h := prop204_binaryBell_add_pBell_multiBell ![m, k]
    (hv.comp fromCoord2.contDiff) (hq.comp fromCoord2.contDiff) (toCoord2 p)
  have hsum : (v ∘ fromCoord2 + q ∘ fromCoord2 : CoordinateSpace 2 → ℝ) =
      (fun r ↦ v r + q r) ∘ fromCoord2 := rfl
  rw [binaryBell2D_def, ← hsum, h]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have heq : (![m, k] - β : Fin 2 → ℕ) = ![m - β 0, k - β 1] := by
    ext i; fin_cases i <;> rfl
  have hβ : β = ![β 0, β 1] := by ext i; fin_cases i <;> rfl
  rw [pBell2D_def, multiBell2D_def, ← hβ, ← heq]

/-- Proposition 2.5: Hopf–Cole transformation `v = ln ψ`
linearizing `Y_n(v)(x) = ∂^n ψ(x) / ψ(x)` for smooth `ψ` with `ψ(x) > 0`. -/
theorem prop205_hopfCole {l : ℕ} (n : Fin l → ℕ) {ψ : CoordinateSpace l → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {x : CoordinateSpace l} (hx : 0 < ψ x) :
    multiBellFn n (fun z ↦ Real.log (ψ z)) x = multiPartialDeriv n ψ x / ψ x :=
  multiBellFn_log_eq_div n hψ hx

/-- Two-dimensional Hopf–Cole identity on `ℝ × ℝ`:
`Y_{m x, k t}(ln ψ)(p) = (∂ₓ^m ∂ₜ^k ψ)(p) / ψ(p)` for smooth `ψ` with `ψ(p) > 0`. -/
theorem multiBell2D_log_eq_div (m k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {p : ℝ × ℝ} (hp : 0 < ψ p) :
    multiBell2D m k (fun q ↦ Real.log (ψ q)) p = (∂ₓ^[m] (∂ₜ^[k] ψ)) p / ψ p := by
  have h := multiBellFn_log_eq_div ![m, k] (hψ.comp fromCoord2.contDiff)
    (by simpa using hp : 0 < (ψ ∘ fromCoord2) (toCoord2 p))
  have hlog : ((fun q ↦ Real.log (ψ q)) ∘ fromCoord2) =
      fun z ↦ Real.log ((ψ ∘ fromCoord2) z) := rfl
  rw [multiBell2D_def, hlog, h, iterPartialX_iterPartialT_eq_multiPartialDeriv hψ m k p]
  simp only [Function.comp_apply, fromCoord2_toCoord2]

end BellSectionTwo

/-! ### 4. Potential Equation and Bilinear Form (Section 3.1) -/

section BilinearRepresentation

/-- Homogeneous balance equation (`Eq. (3.1)`): balancing `u_{xxxx}` (order `m + 4`) with
`(u^2)_{xx}` (order `2m + 2`) uniquely yields `m = 2`. -/
theorem homogBalance_eq (m : ℕ) : m + 4 = 2 * m + 2 ↔ m = 2 := by omega

/-- Parametric potential Boussinesq residual (`\label{eq304}` with parameter `c`):
`q_{tt} - q_{xx} + c q_{xx}^2 + (1 / 3) q_{xxxx}`. -/
def potentialBoussinesqParamResidual (c : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∂ₜ^[2] q p - ∂ₓ^[2] q p + c * (∂ₓ^[2] q p) ^ 2 + (1 / 3 : ℝ) * ∂ₓ^[4] q p

/-- Definitional formula for `potentialBoussinesqParamResidual`. -/
theorem potentialBoussinesqParamResidual_def (c : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    potentialBoussinesqParamResidual c q p =
      ∂ₜ^[2] q p - ∂ₓ^[2] q p + c * (∂ₓ^[2] q p) ^ 2 + (1 / 3 : ℝ) * ∂ₓ^[4] q p := rfl

/-- Standard potential Boussinesq residual (`\label{eq304}`, `c = 1`):
`E(q) = q_{tt} - q_{xx} + q_{xx}^2 + (1 / 3) q_{xxxx}`. -/
def potentialBoussinesqResidual (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  potentialBoussinesqParamResidual 1 q p

/-- Definitional formula for `potentialBoussinesqResidual`. -/
theorem potentialBoussinesqResidual_def (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    potentialBoussinesqResidual q p =
      ∂ₜ^[2] q p - ∂ₓ^[2] q p + (∂ₓ^[2] q p) ^ 2 + (1 / 3 : ℝ) * ∂ₓ^[4] q p := by
  simp [potentialBoussinesqResidual, potentialBoussinesqParamResidual_def]

/-- Differentiating the parametric potential equation twice in `x`
(`\label{eq302}`–`\label{eq304}`): for `u = c q_{xx}`,
`goodBoussinesqResidual u p = c * ∂ₓ² (potentialBoussinesqParamResidual c q) p`. -/
theorem goodBoussinesq_of_potential (c : ℝ) {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (p : ℝ × ℝ) :
    goodBoussinesqResidual (fun r ↦ c * ∂ₓ^[2] q r) p =
      c * ∂ₓ^[2] (potentialBoussinesqParamResidual c q) p := by
  have hq2 : ContDiff ℝ ∞ (∂ₓ^[2] q) := contDiff_partialX_iterate hq 2
  have hq4 : ContDiff ℝ ∞ (∂ₓ^[4] q) := contDiff_partialX_iterate hq 4
  have hqt2 : ContDiff ℝ ∞ (∂ₜ^[2] q) := contDiff_partialT_iterate hq 2
  have hsq : ContDiff ℝ ∞ (fun r ↦ (∂ₓ^[2] q r) ^ 2) := hq2.pow 2
  have hu_t2 : ∂ₜ^[2] (fun r ↦ c * ∂ₓ^[2] q r) p = c * ∂ₓ^[2] (∂ₜ^[2] q) p := by
    rw [partialT_iterate_const_mul 2 c hq2]
    change c * ∂ₜ^[2] (∂ₓ^[2] q) p = _
    rw [partialT_iterate_partialX_iterate_comm hq 2 2 p]
  have hu_x2 : ∂ₓ^[2] (fun r ↦ c * ∂ₓ^[2] q r) p = c * ∂ₓ^[4] q p := by
    rw [partialX_iterate_const_mul 2 c hq2]
    change c * ∂ₓ^[2] (∂ₓ^[2] q) p = _
    rw [← Function.iterate_add_apply]
  have hu_x4 : ∂ₓ^[4] (fun r ↦ c * ∂ₓ^[2] q r) p = c * ∂ₓ^[2] (∂ₓ^[4] q) p := by
    rw [partialX_iterate_const_mul 4 c hq2]
    change c * ∂ₓ^[4] (∂ₓ^[2] q) p = _
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  have hu_sq : ∂ₓ^[2] (fun r ↦ (c * ∂ₓ^[2] q r) ^ 2) p =
      c * (c * ∂ₓ^[2] (fun r ↦ (∂ₓ^[2] q r) ^ 2) p) := by
    have hfun : (fun r ↦ (c * ∂ₓ^[2] q r) ^ 2) = fun r ↦ c ^ 2 * (∂ₓ^[2] q r) ^ 2 := by
      ext r; ring
    rw [hfun, partialX_iterate_const_mul 2 (c ^ 2) hsq]; ring
  have hpot_eq : potentialBoussinesqParamResidual c q =
      fun r ↦ ((∂ₜ^[2] q r - ∂ₓ^[2] q r) + c * (∂ₓ^[2] q r) ^ 2) + (1 / 3 : ℝ) * ∂ₓ^[4] q r := by
    ext r; rw [potentialBoussinesqParamResidual_def]
  rw [goodBoussinesqResidual_def, hu_t2, hu_x2, hu_x4, hu_sq, hpot_eq,
    partialX_iterate_add 2 ((hqt2.sub hq2).add (contDiff_const.mul hsq)) (contDiff_const.mul hq4),
    partialX_iterate_add 2 (hqt2.sub hq2) (contDiff_const.mul hsq),
    partialX_iterate_sub 2 hqt2 hq2,
    partialX_iterate_const_mul 2 c hsq,
    partialX_iterate_const_mul 2 (1 / 3 : ℝ) hq4]
  dsimp only
  rw [← Function.iterate_add_apply (f := ∂ₓ) 2 2 q]
  ring

/-- If `q` solves `E(q) = 0`, then `u = q_{xx}` solves the Good Boussinesq
equation. -/
theorem isGoodBoussinesqSolution_of_potential {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hE : ∀ p, potentialBoussinesqResidual q p = 0) :
    IsGoodBoussinesqSolution (∂ₓ^[2] q) := by
  refine ⟨contDiff_partialX_iterate hq 2, fun p ↦ ?_⟩
  have h := goodBoussinesq_of_potential 1 hq p
  have hE0 : potentialBoussinesqParamResidual 1 q = 0 := by ext r; exact hE r
  simp only [one_mul] at h
  rw [h, hE0]
  simp [partialX_def]

/-- $P$-polynomial form of the potential Boussinesq equation:
`P_{2t}(q) - P_{2x}(q) + (1 / 3) P_{4x}(q) = E(q)`. -/
theorem potentialBoussinesq_eq_pBell2D {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (p : ℝ × ℝ) :
    pBell2D 0 2 q p - pBell2D 2 0 q p + (1 / 3 : ℝ) * pBell2D 4 0 q p =
      potentialBoussinesqResidual q p := by
  rw [pBell2D_0_2 hq p, pBell2D_2_0 hq p, pBell2D_4_0 hq p, potentialBoussinesqResidual_def]
  ring

/-- Hirota bilinear operator for the Good Boussinesq equation:
`(D_t^2 - D_x^2 + (1 / 3) D_x^4) F · G`. -/
def bilinearBoussinesqOp (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  hirotaD2D 0 2 F G p - hirotaD2D 2 0 F G p + (1 / 3 : ℝ) * hirotaD2D 4 0 F G p

/-- Definitional formula for `bilinearBoussinesqOp`. -/
theorem bilinearBoussinesqOp_def (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp F G p =
      hirotaD2D 0 2 F G p - hirotaD2D 2 0 F G p + (1 / 3 : ℝ) * hirotaD2D 4 0 F G p := rfl

private lemma mpd2_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m k : ℕ) (p : ℝ × ℝ) :
    multiPartialDeriv ![m, k] (f ∘ fromCoord2) (toCoord2 p) = (∂ₓ^[m] (∂ₜ^[k] f)) p :=
  (iterPartialX_iterPartialT_eq_multiPartialDeriv hf m k p).symm

private lemma hirota_word2 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (m k : ℕ) (α : List (Fin 2)) (hα : multiIndexWord ![m, k] = α) (p : ℝ × ℝ) :
    hirotaD2D m k F G p =
      (α.sublists'.revzip.map fun q ↦
        (-1 : ℝ) ^ q.2.length * (∂ₓ^[q.1.count 0] (∂ₜ^[q.1.count 1] F)) p *
          (∂ₓ^[q.2.count 0] (∂ₜ^[q.2.count 1] G)) p).sum := by
  rw [hirotaD2D_def, hirotaD_eq_sum_revzip, hα]
  congr 1; refine List.map_congr_left fun q _ ↦ ?_
  have hw1 : wordMultiIndex q.1 = ![q.1.count 0, q.1.count 1] := by
    ext i; fin_cases i <;> rfl
  have hw2 : wordMultiIndex q.2 = ![q.2.count 0, q.2.count 1] := by
    ext i; fin_cases i <;> rfl
  rw [hw1, hw2, mpd2_eq hF, mpd2_eq hG]

/-- Explicit derivative expansion of `D_x F · G = F_x G - F G_x`. -/
theorem hirotaD2D_1_0 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) : hirotaD2D 1 0 F G p = ∂ₓ F p * G p - F p * ∂ₓ G p := by
  have h := hirota_word2 hF hG 1 0 [0] (by decide) p
  simp only [List.revzip, List.sublists'_cons, List.sublists'_nil, List.map_cons,
    List.map_nil] at h
  rw [h]; simp; ring

/-- Explicit derivative expansion of `D_t F · G = F_t G - F G_t`. -/
theorem hirotaD2D_0_1 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) : hirotaD2D 0 1 F G p = ∂ₜ F p * G p - F p * ∂ₜ G p := by
  have h := hirota_word2 hF hG 0 1 [1] (by decide) p
  simp only [List.revzip, List.sublists'_cons, List.sublists'_nil, List.map_cons,
    List.map_nil] at h
  rw [h]; simp; ring

/-- Explicit derivative expansion of `D_x^2 F · G = F_{xx} G - 2 F_x G_x + F G_{xx}`. -/
theorem hirotaD2D_2_0 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) :
    hirotaD2D 2 0 F G p = ∂ₓ^[2] F p * G p - 2 * ∂ₓ F p * ∂ₓ G p + F p * ∂ₓ^[2] G p := by
  have h := hirota_word2 hF hG 2 0 [0, 0] (by decide) p
  simp only [List.revzip, List.sublists'_cons, List.sublists'_nil, List.map_cons,
    List.map_nil] at h
  rw [h]; simp; ring

/-- Explicit derivative expansion of `D_t^2 F · G = F_{tt} G - 2 F_t G_t + F G_{tt}`. -/
theorem hirotaD2D_0_2 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) :
    hirotaD2D 0 2 F G p = ∂ₜ^[2] F p * G p - 2 * ∂ₜ F p * ∂ₜ G p + F p * ∂ₜ^[2] G p := by
  have h := hirota_word2 hF hG 0 2 [1, 1] (by decide) p
  simp only [List.revzip, List.sublists'_cons, List.sublists'_nil, List.map_cons,
    List.map_nil] at h
  rw [h]; simp; ring

/-- Explicit derivative expansion of `D_x D_t F · G = F_{xt} G - F_x G_t - F_t G_x + F G_{xt}`. -/
theorem hirotaD2D_1_1 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) :
    hirotaD2D 1 1 F G p =
      ∂ₓ (∂ₜ F) p * G p - ∂ₓ F p * ∂ₜ G p - ∂ₜ F p * ∂ₓ G p + F p * ∂ₓ (∂ₜ G) p := by
  have h := hirota_word2 hF hG 1 1 [0, 1] (by decide) p
  simp only [List.revzip, List.sublists'_cons, List.sublists'_nil, List.map_cons,
    List.map_nil] at h
  rw [h]; simp; ring

/-- Explicit derivative expansion of
`D_x^3 F · G = F_{xxx} G - 3 F_{xx} G_x + 3 F_x G_{xx} - F G_{xxx}`. -/
theorem hirotaD2D_3_0 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) :
    hirotaD2D 3 0 F G p =
      ∂ₓ^[3] F p * G p - 3 * ∂ₓ^[2] F p * ∂ₓ G p + 3 * ∂ₓ F p * ∂ₓ^[2] G p -
        F p * ∂ₓ^[3] G p := by
  have h := hirota_word2 hF hG 3 0 [0, 0, 0] (by decide) p
  simp only [List.revzip, List.sublists'_cons, List.sublists'_nil, List.map_cons,
    List.map_nil] at h
  rw [h]; simp; ring

/-- Explicit derivative expansion of
`D_x^4 F · G = F_{xxxx} G - 4 F_{xxx} G_x + 6 F_{xx} G_{xx} - 4 F_x G_{xxx} + F G_{xxxx}`. -/
theorem hirotaD2D_4_0 {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) :
    hirotaD2D 4 0 F G p =
      ∂ₓ^[4] F p * G p - 4 * ∂ₓ^[3] F p * ∂ₓ G p + 6 * ∂ₓ^[2] F p * ∂ₓ^[2] G p -
        4 * ∂ₓ F p * ∂ₓ^[3] G p + F p * ∂ₓ^[4] G p := by
  have h := hirota_word2 hF hG 4 0 [0, 0, 0, 0] (by decide) p
  simp only [List.revzip, List.sublists'_cons, List.sublists'_nil, List.map_cons,
    List.map_nil] at h
  rw [h]; simp; ring

/-- Explicit derivative expansion of `(D_t^2 - D_x^2 + (1 / 3) D_x^4) F · G`. -/
theorem bilinearBoussinesqOp_eq {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (p : ℝ × ℝ) :
    bilinearBoussinesqOp F G p =
      (∂ₜ^[2] F p * G p - 2 * ∂ₜ F p * ∂ₜ G p + F p * ∂ₜ^[2] G p) -
      (∂ₓ^[2] F p * G p - 2 * ∂ₓ F p * ∂ₓ G p + F p * ∂ₓ^[2] G p) +
      (1 / 3 : ℝ) * (∂ₓ^[4] F p * G p - 4 * ∂ₓ^[3] F p * ∂ₓ G p +
        6 * ∂ₓ^[2] F p * ∂ₓ^[2] G p - 4 * ∂ₓ F p * ∂ₓ^[3] G p + F p * ∂ₓ^[4] G p) := by
  rw [bilinearBoussinesqOp_def, hirotaD2D_0_2 hF hG p, hirotaD2D_2_0 hF hG p, hirotaD2D_4_0 hF hG p]

/-- Diagonal derivative expansion (`Eq. (4.9)`):
`(D_t^2 - D_x^2 + (1 / 3) D_x^4) F · F =`
`2 F_{tt} F - 2 F_t^2 - 2 F F_{xx} + 2 F_x^2 + (2 / 3) F F_{4x} -`
`(8 / 3) F_x F_{3x} + 2 F_{xx}^2`. -/
theorem bilinearBoussinesqOp_self_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    bilinearBoussinesqOp F F p =
      2 * ∂ₜ^[2] F p * F p - 2 * (∂ₜ F p) ^ 2 - 2 * F p * ∂ₓ^[2] F p + 2 * (∂ₓ F p) ^ 2 +
        (2 / 3 : ℝ) * F p * ∂ₓ^[4] F p - (8 / 3 : ℝ) * ∂ₓ F p * ∂ₓ^[3] F p +
        2 * (∂ₓ^[2] F p) ^ 2 := by
  rw [bilinearBoussinesqOp_eq hF hF p]; ring

/-- Bilinearity of `bilinearBoussinesqOp` in the left argument. -/
theorem bilinearBoussinesqOp_add_left {F₁ F₂ G : ℝ × ℝ → ℝ}
    (hF₁ : ContDiff ℝ ∞ F₁) (hF₂ : ContDiff ℝ ∞ F₂) (hG : ContDiff ℝ ∞ G) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (fun q ↦ F₁ q + F₂ q) G p =
      bilinearBoussinesqOp F₁ G p + bilinearBoussinesqOp F₂ G p := by
  have h1 : ContDiff ℝ ∞ (∂ₜ (fun q ↦ F₁ q + F₂ q)) := (hF₁.add hF₂).partialT
  rw [bilinearBoussinesqOp_eq (hF₁.add hF₂) hG p, bilinearBoussinesqOp_eq hF₁ hG p,
    bilinearBoussinesqOp_eq hF₂ hG p, partialT_add hF₁ hF₂ p, partialX_add hF₁ hF₂ p,
    partialT_iterate_add 2 hF₁ hF₂, partialX_iterate_add 2 hF₁ hF₂,
    partialX_iterate_add 3 hF₁ hF₂, partialX_iterate_add 4 hF₁ hF₂]
  simp; ring

/-- Bilinearity of `bilinearBoussinesqOp` in the right argument. -/
theorem bilinearBoussinesqOp_add_right {F G₁ G₂ : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG₁ : ContDiff ℝ ∞ G₁) (hG₂ : ContDiff ℝ ∞ G₂) (p : ℝ × ℝ) :
    bilinearBoussinesqOp F (fun q ↦ G₁ q + G₂ q) p =
      bilinearBoussinesqOp F G₁ p + bilinearBoussinesqOp F G₂ p := by
  rw [bilinearBoussinesqOp_eq hF (hG₁.add hG₂) p, bilinearBoussinesqOp_eq hF hG₁ p,
    bilinearBoussinesqOp_eq hF hG₂ p, partialT_add hG₁ hG₂ p, partialX_add hG₁ hG₂ p,
    partialT_iterate_add 2 hG₁ hG₂, partialX_iterate_add 2 hG₁ hG₂,
    partialX_iterate_add 3 hG₁ hG₂, partialX_iterate_add 4 hG₁ hG₂]
  simp; ring

/-- Scalar homogeneity of `bilinearBoussinesqOp` in the left argument. -/
theorem bilinearBoussinesqOp_const_mul_left (c : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (fun q ↦ c * F q) G p = c * bilinearBoussinesqOp F G p := by
  rw [bilinearBoussinesqOp_eq (contDiff_const.mul hF) hG p, bilinearBoussinesqOp_eq hF hG p,
    partialT_const_mul c hF p, partialX_const_mul c hF p,
    partialT_iterate_const_mul 2 c hF, partialX_iterate_const_mul 2 c hF,
    partialX_iterate_const_mul 3 c hF, partialX_iterate_const_mul 4 c hF]
  simp; ring

/-- Scalar homogeneity of `bilinearBoussinesqOp` in the right argument. -/
theorem bilinearBoussinesqOp_const_mul_right (c : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (p : ℝ × ℝ) :
    bilinearBoussinesqOp F (fun q ↦ c * G q) p = c * bilinearBoussinesqOp F G p := by
  rw [bilinearBoussinesqOp_eq hF (contDiff_const.mul hG) p, bilinearBoussinesqOp_eq hF hG p,
    partialT_const_mul c hG p, partialX_const_mul c hG p,
    partialT_iterate_const_mul 2 c hG, partialX_iterate_const_mul 2 c hG,
    partialX_iterate_const_mul 3 c hG, partialX_iterate_const_mul 4 c hG]
  simp; ring

/-- Bilinear logarithmic bridge (`\label{eq305}`–`\label{eq306}`): for smooth `F > 0`,
`E(2 ln F) = F⁻² (D_t^2 - D_x^2 + (1 / 3) D_x^4) F · F`. -/
theorem bilinearBoussinesq_log_bridge {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p, 0 < F p) (p : ℝ × ℝ) :
    potentialBoussinesqResidual (fun q ↦ 2 * Real.log (F q)) p =
      (F p ^ 2)⁻¹ * bilinearBoussinesqOp F F p := by
  have hlog : ContDiff ℝ ∞ (fun q ↦ 2 * Real.log (F q)) :=
    contDiff_const.mul (contDiff_log_of_pos hF hpos)
  rw [← potentialBoussinesq_eq_pBell2D hlog p,
    pBell2D_two_mul_log_eq_hirotaD2D_div 0 2 hF (hpos p),
    pBell2D_two_mul_log_eq_hirotaD2D_div 2 0 hF (hpos p),
    pBell2D_two_mul_log_eq_hirotaD2D_div 4 0 hF (hpos p),
    bilinearBoussinesqOp_def]
  ring

/-- Main theorem of Section 3.1: if `F : ℝ × ℝ → ℝ` is smooth, everywhere
positive, and solves `(D_t^2 - D_x^2 + (1 / 3) D_x^4) F · F = 0`, then `u = 2 (ln F)_{xx}` solves
the Good Boussinesq equation. -/
theorem isGoodBoussinesqSolution_of_bilinear {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p, 0 < F p) (hbil : ∀ p, bilinearBoussinesqOp F F p = 0) :
    IsGoodBoussinesqSolution (fun p ↦ 2 * ∂ₓ^[2] (fun q ↦ Real.log (F q)) p) := by
  have hlog : ContDiff ℝ ∞ (fun q ↦ Real.log (F q)) := contDiff_log_of_pos hF hpos
  have h2log : ContDiff ℝ ∞ (fun q ↦ 2 * Real.log (F q)) := contDiff_const.mul hlog
  have hE : ∀ p, potentialBoussinesqResidual (fun q ↦ 2 * Real.log (F q)) p = 0 := fun p ↦ by
    rw [bilinearBoussinesq_log_bridge hF hpos p, hbil p, mul_zero]
  have hsol := isGoodBoussinesqSolution_of_potential h2log hE
  have hu_eq : ∂ₓ^[2] (fun q ↦ 2 * Real.log (F q)) =
      fun p ↦ 2 * ∂ₓ^[2] (fun q ↦ Real.log (F q)) p :=
    partialX_iterate_const_mul 2 2 hlog
  rwa [hu_eq] at hsol

end BilinearRepresentation

end Papers.arxiv_2305_06853
