module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Lasjaunias, Jean-Paul Tran, "A note
   on the equality $\pi^2/6= \sum_{n\geq 1} 1/n^2$", arXiv:2312.02245 (v1),
   https://arxiv.org/abs/2312.02245v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_02245/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_02245.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Second-Order Differential Equation for $(\arcsin(x))^2$ (`arXiv:2312.02245v1`)

This module proves Equations `(3)` and `(4)` of Alain Lasjaunias and Jean-Paul Tran,
*A note on the equality $\pi^2/6 = \sum_{n=1}^{\infty} 1/n^2$* (`arXiv:2312.02245v1`),
computing the first and second derivatives of $f(x) = (\arcsin(x))^2$ on $(-1, 1)$ and
establishing the ordinary differential equation $(1 - x^2) f''(x) = 2 + x f'(x)$.

## Main declarations

* `Papers.arxiv_2312_02245.hasDerivAt_f` and `Papers.arxiv_2312_02245.deriv_f`:
  Equation `(3)` first derivative $f'(x) = 2 \arcsin(x) (1 - x^2)^{-1/2}$ on $(-1, 1)$.
* `Papers.arxiv_2312_02245.hasDerivAt_f_deriv` and `Papers.arxiv_2312_02245.deriv_deriv_f`:
  Equation `(3)` second derivative
  $f''(x) = 2 ((1 - x^2)^{-1/2})^2 + 2 \arcsin(x) x (1 - x^2)^{-3/2}$ on $(-1, 1)$.
* `Papers.arxiv_2312_02245.two_mul_arcsin_eq`: algebraic bridge
  $2 \arcsin(x) = (1 - x^2)^{1/2} f'(x)$ on $(-1, 1)$.
* `Papers.arxiv_2312_02245.ode_f`: Equation `(4)`,
  $(1 - x^2) f''(x) = 2 + x f'(x)$ for $x \in (-1, 1)$.

## Source correspondence

* `main.tex` (lines 37–40, Equations `(3)` and `(4)`):
  - Equation `(3)`: `hasDerivAt_f`, `deriv_f`, `hasDerivAt_f_deriv`, `deriv_deriv_f`.
  - Equation `(4)`: `two_mul_arcsin_eq`, `ode_f`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2312_02245

private lemma one_sub_sq_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

private lemma inv_sqrt_one_sub_sq_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    1 / Real.sqrt (1 - x ^ 2) = (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by
  have hpos := one_sub_sq_pos hx
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  congr 1
  norm_num

/-- Second derivative of $g(x) = \arcsin(x)$:
$g''(x) = x (1 - x^2)^{-3/2}$ for $x \in (-1, 1)$. -/
theorem hasDerivAt_arcsin_deriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (-1 / 2 : ℝ)) (x * (1 - x ^ 2) ^ (-3 / 2 : ℝ)) x := by
  have hpos := one_sub_sq_pos hx
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    simpa [Pi.sub_def] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
  have hrpow := hbase.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hpos.ne')
  convert hrpow using 1
  have hexp : (-1 / 2 : ℝ) - 1 = (-3 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

/-- Equation `(3)` (first derivative):
$f'(x) = 2 \arcsin(x) (1 - x^2)^{-1/2}$ for $x \in (-1, 1)$. -/
theorem hasDerivAt_f {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt f (2 * Real.arcsin x * (1 - x ^ 2) ^ (-1 / 2 : ℝ)) x := by
  have harcsin : HasDerivAt Real.arcsin ((1 - x ^ 2) ^ (-1 / 2 : ℝ)) x := by
    rw [← inv_sqrt_one_sub_sq_eq hx]
    exact Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  have hsq : HasDerivAt (fun t : ℝ ↦ (Real.arcsin t) ^ 2)
      (((2 : ℕ) : ℝ) * Real.arcsin x ^ 1 * (1 - x ^ 2) ^ (-1 / 2 : ℝ)) x :=
    harcsin.pow 2
  have heq : f = fun t : ℝ ↦ (Real.arcsin t) ^ 2 := funext f_def
  rw [heq]
  simpa using hsq

/-- Explicit formula for `deriv f x` on `(-1, 1)`. -/
theorem deriv_f {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv f x = 2 * Real.arcsin x * (1 - x ^ 2) ^ (-1 / 2 : ℝ) :=
  (hasDerivAt_f hx).deriv

/-- Equation `(3)` (second derivative):
$f''(x) = 2 ((1 - x^2)^{-1/2})^2 + 2 \arcsin(x) x (1 - x^2)^{-3/2}$ for $x \in (-1, 1)$. -/
theorem hasDerivAt_f_deriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin t * (1 - t ^ 2) ^ (-1 / 2 : ℝ))
      (2 * ((1 - x ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 +
        2 * Real.arcsin x * (x * (1 - x ^ 2) ^ (-3 / 2 : ℝ))) x := by
  have harcsin : HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin t) (2 * (1 - x ^ 2) ^ (-1 / 2 : ℝ)) x := by
    rw [← inv_sqrt_one_sub_sq_eq hx]
    exact (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).const_mul 2
  have hmul := harcsin.mul (hasDerivAt_arcsin_deriv hx)
  convert hmul using 1
  ring

/-- Explicit formula for `deriv (deriv f) x` on `(-1, 1)`. -/
theorem deriv_deriv_f {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv f) x =
      2 * ((1 - x ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 +
        2 * Real.arcsin x * (x * (1 - x ^ 2) ^ (-3 / 2 : ℝ)) := by
  have heq : EqOn (deriv f) (fun t : ℝ ↦ 2 * Real.arcsin t * (1 - t ^ 2) ^ (-1 / 2 : ℝ))
      (Ioo (-1 : ℝ) 1) := fun _ ht ↦ deriv_f ht
  have h1 : deriv (deriv f) x =
      deriv (fun t : ℝ ↦ 2 * Real.arcsin t * (1 - t ^ 2) ^ (-1 / 2 : ℝ)) x :=
    (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq
  rw [h1, (hasDerivAt_f_deriv hx).deriv]

/-- Algebraic bridge from `(3)`: $2 \arcsin(x) = (1 - x^2)^{1/2} f'(x)$ for $x \in (-1, 1)$. -/
theorem two_mul_arcsin_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    2 * Real.arcsin x = (1 - x ^ 2) ^ (1 / 2 : ℝ) * deriv f x := by
  have hpos := one_sub_sq_pos hx
  rw [deriv_f hx]
  have hrpow : (1 - x ^ 2) ^ (1 / 2 : ℝ) * (1 - x ^ 2) ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hpos]
    norm_num
  calc
    2 * Real.arcsin x = (2 * Real.arcsin x) * 1 := (mul_one _).symm
    _ = (2 * Real.arcsin x) * ((1 - x ^ 2) ^ (1 / 2 : ℝ) * (1 - x ^ 2) ^ (-1 / 2 : ℝ)) := by
      rw [hrpow]
    _ = (1 - x ^ 2) ^ (1 / 2 : ℝ) * (2 * Real.arcsin x * (1 - x ^ 2) ^ (-1 / 2 : ℝ)) := by ring

/-- Equation `(4)`: second-order linear differential equation
$(1 - x^2) f''(x) = 2 + x f'(x)$ for $x \in (-1, 1)$. -/
theorem ode_f {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) * deriv (deriv f) x = 2 + x * deriv f x := by
  have hpos := one_sub_sq_pos hx
  rw [deriv_deriv_f hx, deriv_f hx]
  have h1 : (1 - x ^ 2) * ((1 - x ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 = 1 := by
    have hsq : ((1 - x ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 = (1 - x ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
        show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hsq, mul_inv_cancel₀ hpos.ne']
  have h2 :
      (1 - x ^ 2) * (x * (1 - x ^ 2) ^ (-3 / 2 : ℝ)) = x * (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by
    have hrpow : (1 - x ^ 2) * (1 - x ^ 2) ^ (-3 / 2 : ℝ) = (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by
      have hr1 : (1 - x ^ 2) * (1 - x ^ 2) ^ (-3 / 2 : ℝ) =
          (1 - x ^ 2) ^ (1 : ℝ) * (1 - x ^ 2) ^ (-3 / 2 : ℝ) := by
        rw [Real.rpow_one]
      rw [hr1, ← Real.rpow_add hpos]
      congr 1
      norm_num
    calc
      (1 - x ^ 2) * (x * (1 - x ^ 2) ^ (-3 / 2 : ℝ))
        = x * ((1 - x ^ 2) * (1 - x ^ 2) ^ (-3 / 2 : ℝ)) := by ring
      _ = x * (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by rw [hrpow]
  calc
    (1 - x ^ 2) * (2 * ((1 - x ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 +
        2 * Real.arcsin x * (x * (1 - x ^ 2) ^ (-3 / 2 : ℝ)))
      = 2 * ((1 - x ^ 2) * ((1 - x ^ 2) ^ (-1 / 2 : ℝ)) ^ 2) +
          2 * Real.arcsin x * ((1 - x ^ 2) * (x * (1 - x ^ 2) ^ (-3 / 2 : ℝ))) := by ring
    _ = 2 * 1 + 2 * Real.arcsin x * (x * (1 - x ^ 2) ^ (-1 / 2 : ℝ)) := by rw [h1, h2]
    _ = 2 + x * (2 * Real.arcsin x * (1 - x ^ 2) ^ (-1 / 2 : ℝ)) := by ring

end Papers.arxiv_2312_02245

end
