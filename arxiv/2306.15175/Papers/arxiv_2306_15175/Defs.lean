module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import PaperLib.Analysis.SpecialFunctions.Sinc

/-!
# Definitions for SE- and DE-Sinc Collocation Methods

This module defines the core mathematical objects of Okayama, Hara, and Goto
(`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`) on canonical `Mathlib` and `PaperLib`
carriers:

* Shifted and scaled Sinc basis functions `sincBasis` built on `Real.sinc`
  (`\label{eq:Sinc-approximation}`).
* Complex strip domains `stripDomain` and the Single-Exponential (`seTransform`, `seInv`,
  `seTransformC`, `seDomain`) and Double-Exponential (`deTransform`, `deInv`, `deTransformC`,
  `deDomain`) conformal transformations.
* Step-size and truncation-index formulas (`seTruncM`, `seTruncN`, `seStep`, `deStep`,
  `deTruncM`, `deTruncN`) from `\label{eq:def-MN}`, `\label{eq:def-h}`, `\label{eq:def-h-DE}`,
  and `\label{eq:def-MN-DE}`.
* Boundary-treatment operators (`boundarySub`, `boundaryInterp`, `\label{eq:Hamada-func}`) and
  SE/DE-Sinc approximations (`seSincApprox`, `seSincBoundaryApprox`, `deSincApprox`,
  `deSincBoundaryApprox`).
* Sinc indefinite integration `sincIndefInt` built on `Real.sineIntegral` (`\label{eq:Sinc-indef}`),
  the SE- and DE-Sinc-Nyström linear systems and approximate solutions (`\label{eq:ynMMS}`,
  `\label{renritsuMMS}`, `\label{eq:ynMMD}`, `\label{renritsuMMD}`), and the SE- and
  DE-Sinc-collocation approximate solutions (`\label{eq:ynSE-SCM}`, `\label{eq:ynDE-SCM}`).

## Source correspondence

* `sinc-coll-initval.tex`:
  - Section 2 (`\label{sec:preliminary}`): `sincBasis`, `stripDomain`, `seTransform`, `seInv`,
    `seTransformC`, `seDomain`, `deTransform`, `deInv`, `deTransformC`, `deDomain`,
    `seTruncM`, `seTruncN`, `seStep`, `deStep`, `deTruncM`, `deTruncN`, `boundarySub`,
    `boundaryInterp`, `seSincApprox`, `seSincBoundaryApprox`, `deSincApprox`,
    `deSincBoundaryApprox`, `sincIndefInt`.
  - Section 3 (`\label{sec:SNM}`): `nystromIndefMatrix`, `seSincNystromSystemMatrix`,
    `seSincNystromApprox`, `deSincNystromSystemMatrix`, `deSincNystromApprox`.
  - Section 4 (`\label{sec:SCM}`): `seSincCollocationLimit`, `seSincCollocationApprox`,
    `deSincCollocationLimit`, `deSincCollocationApprox`.
  - Sections 5–6 (`\label{sec:proofs-DE-Sinc}`, `\label{sec:proofs}`): `deSincConst`
    (`\label{eq:Cast}`), `cD` (`\label{eq:c_d}`), `tildeCD` (`\label{eq:tilde_c_d}`).

## Formalization notes

* In Equation (4.1) (`\label{eq:ynSE-SCM}`, `sinc-coll-initval.tex`, line 835), the basis factor
  is printed as `S(k, h)(\phi^{-1}(t))` instead of `S(k, h)(\psi^{-1}(t))`;
  `seSincCollocationApprox` uses `seInv t` (`\psi^{-1}(t)`) in agreement with Equation (2.8)
  and Section 6.1.
-/

@[expose] public section

open Complex Real Set Finset Matrix
open scoped Kronecker

namespace Papers.arxiv_2306_15175

/-! ### 1. Shifted Sinc Basis and Strip Domains -/

/-- The shifted and scaled Sinc basis function
$S(j, h)(x) = \mathrm{sinc}(\pi (x - j h) / h)$ (`\label{eq:Sinc-approximation}`). -/
noncomputable def sincBasis (j : ℤ) (h x : ℝ) : ℝ :=
  Real.sinc (Real.pi * (x - (j : ℝ) * h) / h)

/-- Definitional expansion of `sincBasis`. -/
theorem sincBasis_def (j : ℤ) (h x : ℝ) :
    sincBasis j h x = Real.sinc (Real.pi * (x - (j : ℝ) * h) / h) :=
  rfl

/-- `sincBasis j h` takes the value `1` at the node `j * h`. -/
@[simp, grind =]
theorem sincBasis_node (j : ℤ) (h : ℝ) : sincBasis j h ((j : ℝ) * h) = 1 := by
  simp [sincBasis_def]

/-- `sincBasis` is uniformly bounded in absolute value by `1`. -/
theorem abs_sincBasis_le_one (j : ℤ) (h x : ℝ) : |sincBasis j h x| ≤ 1 :=
  Real.abs_sinc_le_one _

/-- Reflection symmetry `S(-j, h)(-x) = S(j, h)(x)`. -/
theorem sincBasis_neg_neg (j : ℤ) (h x : ℝ) : sincBasis (-j) h (-x) = sincBasis j h x := by
  simp only [sincBasis_def, Int.cast_neg]
  have harg : Real.pi * (-x - -(j : ℝ) * h) / h = -(Real.pi * (x - (j : ℝ) * h) / h) := by ring
  rw [harg, Real.sinc_neg]

/-- Open horizontal strip domain
$\mathscr{D}_d = \{\zeta \in \mathbb{C} : |\mathrm{Im}\,\zeta| < d\}$. -/
def stripDomain (d : ℝ) : Set ℂ :=
  {ζ : ℂ | |ζ.im| < d}

/-- Membership characterization for `stripDomain`. -/
@[simp, grind =]
theorem mem_stripDomain_iff {d : ℝ} {ζ : ℂ} : ζ ∈ stripDomain d ↔ |ζ.im| < d :=
  Iff.rfl

/-! ### 2. Single-Exponential (SE) Transformation -/

/-- Real Single-Exponential (SE) transformation $\psi(x) = \log(1 + e^x)$ mapping $\mathbb{R}$
onto $(0, \infty)$. -/
noncomputable def seTransform (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp x)

/-- Definitional expansion of `seTransform`. -/
theorem seTransform_def (x : ℝ) : seTransform x = Real.log (1 + Real.exp x) :=
  rfl

/-- Derivative $\psi'(x) = e^x / (1 + e^x)$ of the SE transformation. -/
noncomputable def seTransformDeriv (x : ℝ) : ℝ :=
  Real.exp x / (1 + Real.exp x)

/-- Inverse SE transformation $\psi^{-1}(t) = \log(e^t - 1)$ on $(0, \infty)$. -/
noncomputable def seInv (t : ℝ) : ℝ :=
  Real.log (Real.exp t - 1)

/-- Definitional expansion of `seInv`. -/
theorem seInv_def (t : ℝ) : seInv t = Real.log (Real.exp t - 1) :=
  rfl

/-- Complex SE transformation $\psi(\zeta) = \log(1 + e^\zeta)$. -/
noncomputable def seTransformC (ζ : ℂ) : ℂ :=
  Complex.log (1 + Complex.exp ζ)

/-- Definitional expansion of `seTransformC`. -/
theorem seTransformC_def (ζ : ℂ) : seTransformC ζ = Complex.log (1 + Complex.exp ζ) :=
  rfl

/-- Image domain $\psi(\mathscr{D}_d)$ in $\mathbb{C}$. -/
noncomputable def seDomain (d : ℝ) : Set ℂ :=
  seTransformC '' stripDomain d

/-- Membership characterization for `seDomain`. -/
@[simp, grind =]
theorem mem_seDomain_iff {d : ℝ} {z : ℂ} :
    z ∈ seDomain d ↔ ∃ ζ ∈ stripDomain d, seTransformC ζ = z :=
  Iff.rfl

/-- Positivity of `seTransform x` for all `x : ℝ`. -/
theorem seTransform_pos (x : ℝ) : 0 < seTransform x :=
  Real.log_pos (by linarith [Real.exp_pos x])

/-- Left inverse property $\psi^{-1}(\psi(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem seInv_seTransform (x : ℝ) : seInv (seTransform x) = x := by
  simp only [seInv, seTransform]
  rw [Real.exp_log (by linarith [Real.exp_pos x]), add_sub_cancel_left, Real.log_exp]

/-- Right inverse property $\psi(\psi^{-1}(t)) = t$ for all $t > 0$. -/
theorem seTransform_seInv {t : ℝ} (ht : 0 < t) : seTransform (seInv t) = t := by
  simp only [seTransform, seInv]
  have het : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [Real.exp_log het, add_sub_cancel, Real.log_exp]

/-- Compatibility of `seTransformC` and `seTransform` on real arguments. -/
@[simp, grind =]
theorem seTransformC_ofReal (x : ℝ) : seTransformC (x : ℂ) = (seTransform x : ℂ) := by
  simp only [seTransformC, seTransform]
  have hpos : (0 : ℝ) < 1 + Real.exp x := by linarith [Real.exp_pos x]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_log hpos.le]

/-- `seTransformDeriv x` is positive for all `x : ℝ`. -/
theorem seTransformDeriv_pos (x : ℝ) : 0 < seTransformDeriv x :=
  div_pos (Real.exp_pos x) (by linarith [Real.exp_pos x])

/-! ### 3. Double-Exponential (DE) Transformation -/

/-- Real Double-Exponential (DE) transformation $\phi(x) = \log(1 + e^{\pi \sinh x})$ mapping
$\mathbb{R}$ onto $(0, \infty)$. -/
noncomputable def deTransform (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp (Real.pi * Real.sinh x))

/-- Definitional expansion of `deTransform`. -/
theorem deTransform_def (x : ℝ) :
    deTransform x = Real.log (1 + Real.exp (Real.pi * Real.sinh x)) :=
  rfl

/-- Derivative $\phi'(x) = \pi \cosh x \, e^{\pi \sinh x} / (1 + e^{\pi \sinh x})$ of the DE
transformation. -/
noncomputable def deTransformDeriv (x : ℝ) : ℝ :=
  Real.pi * Real.cosh x * Real.exp (Real.pi * Real.sinh x) /
    (1 + Real.exp (Real.pi * Real.sinh x))

/-- Inverse DE transformation
$\phi^{-1}(t) = \mathrm{arsinh}(\log(e^t - 1) / \pi)$ on $(0, \infty)$. -/
noncomputable def deInv (t : ℝ) : ℝ :=
  Real.arsinh (Real.log (Real.exp t - 1) / Real.pi)

/-- Definitional expansion of `deInv`. -/
theorem deInv_def (t : ℝ) : deInv t = Real.arsinh (Real.log (Real.exp t - 1) / Real.pi) :=
  rfl

/-- Complex DE transformation $\phi(\zeta) = \log(1 + e^{\pi \sinh \zeta})$. -/
noncomputable def deTransformC (ζ : ℂ) : ℂ :=
  Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))

/-- Definitional expansion of `deTransformC`. -/
theorem deTransformC_def (ζ : ℂ) :
    deTransformC ζ = Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ)) :=
  rfl

/-- Image domain $\phi(\mathscr{D}_d)$ in $\mathbb{C}$. -/
noncomputable def deDomain (d : ℝ) : Set ℂ :=
  deTransformC '' stripDomain d

/-- Membership characterization for `deDomain`. -/
@[simp, grind =]
theorem mem_deDomain_iff {d : ℝ} {z : ℂ} :
    z ∈ deDomain d ↔ ∃ ζ ∈ stripDomain d, deTransformC ζ = z :=
  Iff.rfl

/-- Positivity of `deTransform x` for all `x : ℝ`. -/
theorem deTransform_pos (x : ℝ) : 0 < deTransform x :=
  Real.log_pos (by linarith [Real.exp_pos (Real.pi * Real.sinh x)])

/-- Left inverse property $\phi^{-1}(\phi(x)) = x$ for all $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem deInv_deTransform (x : ℝ) : deInv (deTransform x) = x := by
  simp only [deInv, deTransform]
  rw [Real.exp_log (by linarith [Real.exp_pos (Real.pi * Real.sinh x)]), add_sub_cancel_left,
    Real.log_exp, mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.arsinh_sinh]

/-- Right inverse property $\phi(\phi^{-1}(t)) = t$ for all $t > 0$. -/
theorem deTransform_deInv {t : ℝ} (ht : 0 < t) : deTransform (deInv t) = t := by
  simp only [deTransform, deInv]
  have het : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [Real.sinh_arsinh, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log het, add_sub_cancel,
    Real.log_exp]

/-- Compatibility of `deTransformC` and `deTransform` on real arguments. -/
@[simp, grind =]
theorem deTransformC_ofReal (x : ℝ) : deTransformC (x : ℂ) = (deTransform x : ℂ) := by
  simp only [deTransformC, deTransform]
  have hpos : (0 : ℝ) < 1 + Real.exp (Real.pi * Real.sinh x) := by
    linarith [Real.exp_pos (Real.pi * Real.sinh x)]
  rw [← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.ofReal_log hpos.le]

/-- `deTransformDeriv x` is positive for all `x : ℝ`. -/
theorem deTransformDeriv_pos (x : ℝ) : 0 < deTransformDeriv x := by
  unfold deTransformDeriv
  have h1 : 0 < Real.pi := Real.pi_pos
  have h2 : 0 < Real.cosh x := Real.cosh_pos x
  have h3 : 0 < Real.exp (Real.pi * Real.sinh x) := Real.exp_pos _
  positivity

/-! ### 4. Mesh Size and Truncation Index Selection Formulas -/

/-- Lower truncation index $M$ for SE-Sinc methods (`\label{eq:def-MN}`). -/
noncomputable def seTruncM (α β : ℝ) (n : ℕ) : ℕ :=
  if min α β = α then n else Nat.ceil ((β / α) * (n : ℝ))

/-- Upper truncation index $N$ for SE-Sinc methods (`\label{eq:def-MN}`). -/
noncomputable def seTruncN (α β : ℝ) (n : ℕ) : ℕ :=
  if min α β = α then Nat.ceil ((α / β) * (n : ℝ)) else n

/-- Mesh size $h = \sqrt{\pi d / (\mu n)}$ for SE-Sinc methods (`\label{eq:def-h}`). -/
noncomputable def seStep (d μ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.pi * d / (μ * (n : ℝ)))

/-- Definitional expansion of `seStep`. -/
theorem seStep_def (d μ : ℝ) (n : ℕ) : seStep d μ n = Real.sqrt (Real.pi * d / (μ * (n : ℝ))) :=
  rfl

/-- Mesh size $h = \mathrm{arsinh}(d n / \mu) / n$ for DE-Sinc methods (`\label{eq:def-h-DE}`). -/
noncomputable def deStep (d μ : ℝ) (n : ℕ) : ℝ :=
  Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)

/-- Definitional expansion of `deStep`. -/
theorem deStep_def (d μ : ℝ) (n : ℕ) : deStep d μ n = Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ) :=
  rfl

/-- Lower truncation index $M$ for DE-Sinc indefinite integration (`\label{eq:def-MN-DE}`). -/
noncomputable def deTruncM (α β d : ℝ) (n : ℕ) : ℕ :=
  let μ := min α β
  let h := deStep d μ n
  if μ = α then n
  else Nat.ceil (Real.arsinh ((β / α) * Real.sinh ((n : ℝ) * h)) / h)

/-- Upper truncation index $N$ for DE-Sinc indefinite integration (`\label{eq:def-MN-DE}`). -/
noncomputable def deTruncN (α β d : ℝ) (n : ℕ) : ℕ :=
  let μ := min α β
  let h := deStep d μ n
  if μ = α then Nat.ceil (Real.arsinh ((α / β) * Real.sinh ((n : ℝ) * h)) / h)
  else n

/-- For positive `α` and `β`, `max (seTruncM α β n) (seTruncN α β n) = n`. -/
theorem max_seTruncM_seTruncN {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    max (seTruncM α β n) (seTruncN α β n) = n := by
  unfold seTruncM seTruncN
  split_ifs with h
  · have hle : α ≤ β := min_eq_left_iff.mp h
    have hceil : Nat.ceil ((α / β) * (n : ℝ)) ≤ n :=
      Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) ((div_le_one hβ).mpr hle))
    exact max_eq_left hceil
  · have hlt : β < α := lt_of_not_ge fun hle ↦ h (min_eq_left hle)
    have hceil : Nat.ceil ((β / α) * (n : ℝ)) ≤ n :=
      Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) ((div_le_one hα).mpr hlt.le))
    exact max_eq_right hceil

/-- Positivity of `deStep d μ n` for `0 < d`, `0 < μ`, and `1 ≤ n`. -/
theorem deStep_pos {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < deStep d μ n := by
  unfold deStep
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  exact div_pos (Real.arsinh_pos_iff.mpr (by positivity)) hn'

/-- Identity `(n : ℝ) * deStep d μ n = Real.arsinh (d * (n : ℝ) / μ)` for `1 ≤ n`. -/
theorem nat_mul_deStep (d μ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * deStep d μ n = Real.arsinh (d * (n : ℝ) / μ) := by
  unfold deStep
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp hn).ne'
  exact mul_div_cancel₀ _ hn'

/-! ### 5. Boundary Treatment and SE/DE-Sinc Approximations -/

/-- Boundary interpolating term $(q + p(e^z - 1)) / e^z$ (`\label{eq:Hamada-func}`). -/
noncomputable def boundaryInterp (p q z : ℂ) : ℂ :=
  (q + p * (Complex.exp z - 1)) / Complex.exp z

/-- Definitional expansion of `boundaryInterp`. -/
theorem boundaryInterp_def (p q z : ℂ) :
    boundaryInterp p q z = (q + p * (Complex.exp z - 1)) / Complex.exp z :=
  rfl

/-- Boundary-subtracted function $f(z) = \tilde{f}(z) - (q + p(e^z - 1)) / e^z$
(`\label{eq:Hamada-func}`). -/
noncomputable def boundarySub (f : ℂ → ℂ) (p q z : ℂ) : ℂ :=
  f z - boundaryInterp p q z

/-- Definitional expansion of `boundarySub`. -/
theorem boundarySub_def (f : ℂ → ℂ) (p q z : ℂ) :
    boundarySub f p q z = f z - boundaryInterp p q z :=
  rfl

/-- Algebraic identity $f(z) = (\tilde{f}(z) - p)(1 - e^{-z}) + (\tilde{f}(z) - q)e^{-z}$. -/
theorem boundarySub_eq_split (f : ℂ → ℂ) (p q z : ℂ) :
    boundarySub f p q z =
      (f z - p) * (1 - Complex.exp (-z)) + (f z - q) * Complex.exp (-z) := by
  simp only [boundarySub, boundaryInterp, Complex.exp_neg]
  have hexp : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  field_simp [hexp]
  ring

/-- SE-Sinc approximation $\sum_{j=-M}^N f(\psi(jh)) S(j, h)(\psi^{-1}(t))$
(`\label{eq:SE-Sinc-approximation}`). -/
noncomputable def seSincApprox (f : ℂ → ℂ) (M N : ℕ) (h t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    f (seTransform ((j : ℝ) * h)) * (sincBasis j h (seInv t) : ℂ)

/-- SE-Sinc approximation with boundary treatment (`\label{eq:general-SE-Sinc}`). -/
noncomputable def seSincBoundaryApprox (f : ℂ → ℂ) (p q : ℂ) (M N : ℕ) (h t : ℝ) : ℂ :=
  boundaryInterp p q (t : ℂ) +
    ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      (f (seTransform ((j : ℝ) * h)) -
        (q + p * (Real.exp ((j : ℝ) * h) : ℂ)) / (1 + (Real.exp ((j : ℝ) * h) : ℂ))) *
      (sincBasis j h (seInv t) : ℂ)

/-- Definitional expansion of `seSincBoundaryApprox`. -/
theorem seSincBoundaryApprox_def (f : ℂ → ℂ) (p q : ℂ) (M N : ℕ) (h t : ℝ) :
    seSincBoundaryApprox f p q M N h t =
      boundaryInterp p q (t : ℂ) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (f (seTransform ((j : ℝ) * h)) -
            (q + p * (Real.exp ((j : ℝ) * h) : ℂ)) / (1 + (Real.exp ((j : ℝ) * h) : ℂ))) *
          (sincBasis j h (seInv t) : ℂ) :=
  rfl

/-- DE-Sinc approximation $\sum_{j=-n}^n f(\phi(jh)) S(j, h)(\phi^{-1}(t))$
(`\label{eq:DE-Sinc-approximation}`). -/
noncomputable def deSincApprox (f : ℂ → ℂ) (n : ℕ) (h t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    f (deTransform ((j : ℝ) * h)) * (sincBasis j h (deInv t) : ℂ)

/-- DE-Sinc approximation with boundary treatment (`\label{eq:general-DE-Sinc}`). -/
noncomputable def deSincBoundaryApprox (f : ℂ → ℂ) (p q : ℂ) (n : ℕ) (h t : ℝ) : ℂ :=
  boundaryInterp p q (t : ℂ) +
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (f (deTransform ((j : ℝ) * h)) -
        (q + p * (Real.exp (Real.pi * Real.sinh ((j : ℝ) * h)) : ℂ)) /
          (1 + (Real.exp (Real.pi * Real.sinh ((j : ℝ) * h)) : ℂ))) *
      (sincBasis j h (deInv t) : ℂ)

/-- Definitional expansion of `deSincBoundaryApprox`. -/
theorem deSincBoundaryApprox_def (f : ℂ → ℂ) (p q : ℂ) (n : ℕ) (h t : ℝ) :
    deSincBoundaryApprox f p q n h t =
      boundaryInterp p q (t : ℂ) +
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (f (deTransform ((j : ℝ) * h)) -
            (q + p * (Real.exp (Real.pi * Real.sinh ((j : ℝ) * h)) : ℂ)) /
              (1 + (Real.exp (Real.pi * Real.sinh ((j : ℝ) * h)) : ℂ))) *
          (sincBasis j h (deInv t) : ℂ) :=
  rfl

/-- Equivalence of `seSincBoundaryApprox f p q M N h t` and
`seSincApprox (boundarySub f p q) M N h t` up to `boundaryInterp p q t`. -/
theorem seSincBoundaryApprox_eq_add_seSincApprox (f : ℂ → ℂ) (p q : ℂ) (M N : ℕ) (h t : ℝ) :
    seSincBoundaryApprox f p q M N h t =
      boundaryInterp p q (t : ℂ) + seSincApprox (boundarySub f p q) M N h t := by
  simp only [seSincBoundaryApprox, seSincApprox, boundarySub, boundaryInterp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hpos : (0 : ℝ) < 1 + Real.exp ((j : ℝ) * h) := by linarith [Real.exp_pos ((j : ℝ) * h)]
  have hne : ((1 + Real.exp ((j : ℝ) * h) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [seTransform, Complex.ofReal_log hpos.le, Complex.exp_log hne]
  push_cast
  field_simp [hne]
  ring

/-- Equivalence of `deSincBoundaryApprox f p q n h t` and `deSincApprox (boundarySub f p q) n h t`
up to `boundaryInterp p q t`. -/
theorem deSincBoundaryApprox_eq_add_deSincApprox (f : ℂ → ℂ) (p q : ℂ) (n : ℕ) (h t : ℝ) :
    deSincBoundaryApprox f p q n h t =
      boundaryInterp p q (t : ℂ) + deSincApprox (boundarySub f p q) n h t := by
  simp only [deSincBoundaryApprox, deSincApprox, boundarySub, boundaryInterp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hpos : (0 : ℝ) < 1 + Real.exp (Real.pi * Real.sinh ((j : ℝ) * h)) := by
    linarith [Real.exp_pos (Real.pi * Real.sinh ((j : ℝ) * h))]
  have hne : ((1 + Real.exp (Real.pi * Real.sinh ((j : ℝ) * h)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  simp only [deTransform, Complex.ofReal_log hpos.le, Complex.exp_log hne]
  push_cast
  field_simp [hne]
  ring

/-! ### 6. Sinc Indefinite Integration, Nyström Systems, and Collocation Methods -/

/-- Sinc indefinite integration kernel $J(j, h)(x) = h (1/2 + \mathrm{Si}(\pi(x - jh)/h) / \pi)$
(`\label{eq:Sinc-indef}`). -/
noncomputable def sincIndefInt (j : ℤ) (h x : ℝ) : ℝ :=
  h * (1 / 2 + Real.sineIntegral (Real.pi * (x - (j : ℝ) * h) / h) / Real.pi)

/-- Coefficient matrix $I_l^{(-1)}$ of Sinc indefinite integration (`\label{renritsuMMS}`). -/
noncomputable def nystromIndefMatrix (M N : ℕ) : Matrix (Fin (M + N + 1)) (Fin (M + N + 1)) ℂ :=
  Matrix.of fun i j ↦
    ((1 / 2 + Real.sineIntegral (Real.pi * ((i.val : ℝ) - (j.val : ℝ))) / Real.pi : ℝ) : ℂ)

/-- SE-Sinc-Nyström system matrix $A_{lm}$ (`\label{thm:SE-Sinc-Nystroem}`). -/
noncomputable def seSincNystromSystemMatrix {m : ℕ} (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M N : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin (M + N + 1)) (Fin m × Fin (M + N + 1)) ℂ :=
  1 - Matrix.of fun p q ↦
    (h : ℂ) * nystromIndefMatrix M N p.2 q.2 *
      (seTransformDeriv (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      K (seTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1

/-- SE-Sinc-Nyström approximate solution $\mathbf{y}^{(l)}(t)$ (`\label{eq:ynMMS}`). -/
noncomputable def seSincNystromApprox {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) : ℂ :=
  r i + ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    ((∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (seTransform ((j : ℝ) * h)) i) *
    (seTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (seInv t) : ℂ)

/-- DE-Sinc-Nyström system matrix $B_{lm}$ (`\label{thm:DE-Sinc-Nystroem}`). -/
noncomputable def deSincNystromSystemMatrix {m : ℕ} (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M N : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin (M + N + 1)) (Fin m × Fin (M + N + 1)) ℂ :=
  1 - Matrix.of fun p q ↦
    (h : ℂ) * nystromIndefMatrix M N p.2 q.2 *
      (deTransformDeriv (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      K (deTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1

/-- DE-Sinc-Nyström approximate solution $\mathbf{y}^{(l)}(t)$ (`\label{eq:ynMMD}`). -/
noncomputable def deSincNystromApprox {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) : ℂ :=
  r i + ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (deTransform ((j : ℝ) * h)) i) *
    (deTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (deInv t) : ℂ)

/-- Terminal value $\mathbf{p}^{(\psi)} = \lim_{t\to\infty}\mathbf{y}^{(l)}(t)$ for the
SE-Sinc-collocation method (`\label{sec:SE-SCM}`). -/
noncomputable def seSincCollocationLimit {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h : ℝ) (i : Fin m) : ℂ :=
  r i + (h : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    ((∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (seTransform ((j : ℝ) * h)) i) *
    (seTransformDeriv ((j : ℝ) * h) : ℂ)

/-- Definitional expansion of `seSincCollocationLimit`. -/
theorem seSincCollocationLimit_def {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h : ℝ) (i : Fin m) :
    seSincCollocationLimit r K g yNodes M N h i =
      r i + (h : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        ((∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * yNodes j k) +
          g (seTransform ((j : ℝ) * h)) i) *
        (seTransformDeriv ((j : ℝ) * h) : ℂ) :=
  rfl

/-- SE-Sinc-collocation approximate solution $\hat{\mathbf{y}}^{(l)}(t)$ (`\label{eq:ynSE-SCM}`). -/
noncomputable def seSincCollocationApprox {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) : ℂ :=
  let pPsi := seSincCollocationLimit r K g yNodes M N h i
  boundaryInterp pPsi (r i) (t : ℂ) +
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      (yNodes k i -
        (r i + pPsi * (Real.exp ((k : ℝ) * h) : ℂ)) / (1 + (Real.exp ((k : ℝ) * h) : ℂ))) *
      (sincBasis k h (seInv t) : ℂ)

/-- Definitional expansion of `seSincCollocationApprox`. -/
theorem seSincCollocationApprox_def {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) :
    seSincCollocationApprox r K g yNodes M N h t i =
      let pPsi := seSincCollocationLimit r K g yNodes M N h i
      boundaryInterp pPsi (r i) (t : ℂ) +
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (yNodes k i -
            (r i + pPsi * (Real.exp ((k : ℝ) * h) : ℂ)) / (1 + (Real.exp ((k : ℝ) * h) : ℂ))) *
          (sincBasis k h (seInv t) : ℂ) :=
  rfl

/-- Terminal value $\mathbf{p}^{(\phi)} = \lim_{t\to\infty}\mathbf{y}^{(l)}(t)$ for the
DE-Sinc-collocation method (`\label{sec:DE-SCM}`). -/
noncomputable def deSincCollocationLimit {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h : ℝ) (i : Fin m) : ℂ :=
  r i + (h : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (deTransform ((j : ℝ) * h)) i) *
    (deTransformDeriv ((j : ℝ) * h) : ℂ)

/-- DE-Sinc-collocation approximate solution $\hat{\mathbf{y}}^{(l)}(t)$ (`\label{eq:ynDE-SCM}`). -/
noncomputable def deSincCollocationApprox {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) : ℂ :=
  let pPhi := deSincCollocationLimit r K g yNodes M N h i
  boundaryInterp pPhi (r i) (t : ℂ) +
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      (yNodes k i -
        (r i + pPhi * (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ)) /
          (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) *
      (sincBasis k h (deInv t) : ℂ)

/-- Definitional expansion of `deSincCollocationApprox`. -/
theorem deSincCollocationApprox_def {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) :
    deSincCollocationApprox r K g yNodes M N h t i =
      let pPhi := deSincCollocationLimit r K g yNodes M N h i
      boundaryInterp pPhi (r i) (t : ℂ) +
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (yNodes k i -
            (r i + pPhi * (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ)) /
              (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) *
          (sincBasis k h (deInv t) : ℂ) :=
  rfl

/-! ### 7. Explicit Error Constants -/

/-- Constant $c_d = 1 + 1 / \cos((\pi/2)\sin d)$ (`\label{eq:c_d}`). -/
noncomputable def cD (d : ℝ) : ℝ :=
  1 + 1 / Real.cos ((Real.pi / 2) * Real.sin d)

/-- Definitional expansion of `cD`. -/
theorem cD_def (d : ℝ) : cD d = 1 + 1 / Real.cos ((Real.pi / 2) * Real.sin d) :=
  rfl

/-- Constant $\tilde{c}_d = 1 + 1 / \cos(d / 2)$ (`\label{eq:tilde_c_d}`). -/
noncomputable def tildeCD (d : ℝ) : ℝ :=
  1 + 1 / Real.cos (d / 2)

/-- Definitional expansion of `tildeCD`. -/
theorem tildeCD_def (d : ℝ) : tildeCD d = 1 + 1 / Real.cos (d / 2) :=
  rfl

/-- Explicit error constant $C_{\dagger}$ in Theorem `thm:DE-Sinc-with-constant`
(`\label{eq:Cast}`). -/
noncomputable def deSincConst (cDagger d μ : ℝ) : ℝ :=
  (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
    (2 / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ))) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) +
      Real.exp (-Real.pi * d * (Real.arsinh (d / μ) - 1) / Real.arsinh (d / μ)) /
        (Real.arsinh (d / μ) * (1 + d / μ) ^ ((1 - μ) / 2)))

/-- Definitional expansion of `deSincConst`. -/
theorem deSincConst_def (cDagger d μ : ℝ) :
    deSincConst cDagger d μ =
      (2 * cDagger / (μ * Real.pi ^ (1 - μ))) *
        (2 / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ))) *
            Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) +
          Real.exp (-Real.pi * d * (Real.arsinh (d / μ) - 1) / Real.arsinh (d / μ)) /
            (Real.arsinh (d / μ) * (1 + d / μ) ^ ((1 - μ) / 2))) :=
  rfl

end Papers.arxiv_2306_15175
