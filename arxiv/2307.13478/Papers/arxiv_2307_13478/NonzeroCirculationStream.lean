module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil M. Marques, Sílvio Gama, Fernando L.
   Pereira, "Analytic characterization of stability islands on two point vortex systems",
   arXiv:2307.13478 (v1), https://arxiv.org/abs/2307.13478. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_13478.ZeroCirculation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stream Function and Asymptotic Limit for $\Gamma_1 + \Gamma_2 \neq 0$ (`arXiv:2307.13478`)

This module formalizes the time-independent stream function, modified stream function,
conservation along passive particle trajectories, symmetric Cassini-oval limit, separatrix
level values, and the $\gamma \to \pm\infty$ ($\Gamma_1 + \Gamma_2 \to 0$) asymptotic reduction
from Sections 2.2 and 3 of Gil M. Marques, Sílvio Gama, and Fernando L. Pereira, *"Analytic
characterization of stability islands on two point vortex systems"*, `arXiv:2307.13478v1`.

## Main declarations

* `nonzeroSumStream` and `nonzeroSumModStream`: Time-independent stream function $\psi(x, y)$
  and modified stream function $\widetilde{\psi}(x, y) = e^{-2\psi(x, y)}$ (Eq. (41)).
* `nonzeroSumModStream_eq_exp`: Equivalence $\widetilde{\psi}(x, y) = e^{-2\psi(x, y)}$ away
  from the two vortex positions $(1 - \gamma, 0)$ and $(-\gamma, 0)$.
* `nonzeroSumAdvectionField`, `hasDerivAt_nonzeroSumStream_along`, and
  `hasDerivAt_nonzeroSumModStream_along`: Autonomous passive advection field in the co-rotating
  frame and conservation of $\psi$ and $\widetilde{\psi}$ along trajectories.
* `nonzeroSumModStream_half`, `nonzeroSumModStream_half_neg_left`,
  `nonzeroSumModStream_half_neg_right`, and `nonzeroSumModStream_half_origin`: Symmetric
  $\gamma = 1/2$ deformed Cassini-oval form, axial reflection symmetries, and origin value $1/4$.
* `nonzeroSumModStream_offAxis_pos` and `nonzeroSumModStream_offAxis_neg`: Exact separatrix level
  value $e^{-(1 - \gamma + \gamma^2)}$ at the off-axis stagnation points
  $p_{3,4} = (\frac{1 - 2\gamma}{2}, \pm\frac{\sqrt{3}}{2})$.
* `tendsto_nonzeroSumAdvectionField_atTop`, `tendsto_nonzeroSumAdvectionField_atBot`,
  `tendsto_nonzeroSumModStream_atTop`, and `tendsto_nonzeroSumModStream_atBot`:
  Asymptotic reduction as $\gamma \to \pm\infty$ ($\Gamma_1 + \Gamma_2 \to 0$) under midpoint
  centering $X = x - (\frac{1}{2} - \gamma)$ and time rescaling $\tau = \gamma t$ to the
  $90^\circ$-rotated zero-total-circulation system (Section 3).

## Source correspondence

* `RSPA_Author_tex.tex`, Section 2.2 (Eqs. (40)–(41)) and Section 3.
-/

public section

namespace Papers.arxiv_2307_13478

open Real Filter Topology

/-- Time-independent stream function $\psi(x, y)$ in the co-rotating frame
(`RSPA_Author_tex.tex`, Section 2.2):
$$\psi(x, y) = -\frac{1}{2}\left[\gamma \log\left((x - (1 - \gamma))^2 + y^2\right) +
  (1 - \gamma) \log\left((x + \gamma)^2 + y^2\right) - (x^2 + y^2)\right].$$ -/
@[expose] noncomputable def nonzeroSumStream (γ x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (γ * Real.log ((x - (1 - γ)) ^ 2 + y ^ 2) +
    (1 - γ) * Real.log ((x + γ) ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2))

/-- Definitional unfolding lemma for `nonzeroSumStream`. -/
theorem nonzeroSumStream_def (γ x y : ℝ) :
    nonzeroSumStream γ x y =
      -(1 / 2 : ℝ) * (γ * Real.log ((x - (1 - γ)) ^ 2 + y ^ 2) +
        (1 - γ) * Real.log ((x + γ) ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2)) :=
  rfl

/-- Modified stream function $\widetilde{\psi}(x, y) = e^{-2\psi(x, y)}$ (Eq. (41)):
$$\widetilde{\psi}(x, y) = \left[(x - (1 - \gamma))^2 + y^2\right]^{\gamma}
  \left[(x + \gamma)^2 + y^2\right]^{1 - \gamma} e^{-(x^2 + y^2)}.$$ -/
@[expose] noncomputable def nonzeroSumModStream (γ x y : ℝ) : ℝ :=
  (((x - (1 - γ)) ^ 2 + y ^ 2) ^ γ) * (((x + γ) ^ 2 + y ^ 2) ^ (1 - γ)) *
    Real.exp (-(x ^ 2 + y ^ 2))

/-- Definitional unfolding lemma for `nonzeroSumModStream`. -/
theorem nonzeroSumModStream_def (γ x y : ℝ) :
    nonzeroSumModStream γ x y =
      (((x - (1 - γ)) ^ 2 + y ^ 2) ^ γ) * (((x + γ) ^ 2 + y ^ 2) ^ (1 - γ)) *
        Real.exp (-(x ^ 2 + y ^ 2)) :=
  rfl

/-- Equivalence $\widetilde{\psi}(x, y) = e^{-2\psi(x, y)}$ away from both vortices
$(1 - \gamma, 0)$ and $(-\gamma, 0)$. -/
theorem nonzeroSumModStream_eq_exp {γ x y : ℝ}
    (h₁ : 0 < (x - (1 - γ)) ^ 2 + y ^ 2) (h₂ : 0 < (x + γ) ^ 2 + y ^ 2) :
    nonzeroSumModStream γ x y = Real.exp (-2 * nonzeroSumStream γ x y) := by
  rw [nonzeroSumModStream_def, nonzeroSumStream_def]
  have harg : -2 * (-(1 / 2 : ℝ) * (γ * Real.log ((x - (1 - γ)) ^ 2 + y ^ 2) +
      (1 - γ) * Real.log ((x + γ) ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2))) =
      Real.log ((x - (1 - γ)) ^ 2 + y ^ 2) * γ +
        Real.log ((x + γ) ^ 2 + y ^ 2) * (1 - γ) + -(x ^ 2 + y ^ 2) := by
    ring
  rw [harg, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos h₁, ← Real.rpow_def_of_pos h₂]

/-- Rescaled 2D autonomous velocity field $F_\gamma(x, y) = (\dot{x}, \dot{y})$ of a passive
particle in the co-rotating frame (`RSPA_Author_tex.tex`, Section 2.2). -/
@[expose] noncomputable def nonzeroSumAdvectionField (γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-γ * p.2 / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) -
      (1 - γ) * p.2 / ((p.1 + γ) ^ 2 + p.2 ^ 2) + p.2,
    (p.1 - (1 - γ)) * γ / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) +
      (1 - γ) * (p.1 + γ) / ((p.1 + γ) ^ 2 + p.2 ^ 2) - p.1)

/-- Definitional unfolding lemma for `nonzeroSumAdvectionField`. -/
theorem nonzeroSumAdvectionField_def (γ : ℝ) (p : ℝ × ℝ) :
    nonzeroSumAdvectionField γ p =
      (-γ * p.2 / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) -
          (1 - γ) * p.2 / ((p.1 + γ) ^ 2 + p.2 ^ 2) + p.2,
        (p.1 - (1 - γ)) * γ / ((p.1 - (1 - γ)) ^ 2 + p.2 ^ 2) +
          (1 - γ) * (p.1 + γ) / ((p.1 + γ) ^ 2 + p.2 ^ 2) - p.1) :=
  rfl

/-- Conservation of the stream function $\psi(x(t), y(t))$ along any trajectory of
`nonzeroSumAdvectionField γ` away from $(1 - \gamma, 0)$ and $(-\gamma, 0)$. -/
theorem hasDerivAt_nonzeroSumStream_along {γ : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (nonzeroSumAdvectionField γ (x t, y t)).1 t)
    (hy : HasDerivAt y (nonzeroSumAdvectionField γ (x t, y t)).2 t)
    (h₁ : (x t - (1 - γ)) ^ 2 + (y t) ^ 2 ≠ 0)
    (h₂ : (x t + γ) ^ 2 + (y t) ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ nonzeroSumStream γ (x s) (y s)) 0 t := by
  have hx2 : HasDerivAt (fun s : ℝ ↦ (x s) ^ 2)
      (2 * x t * (nonzeroSumAdvectionField γ (x t, y t)).1) t := by
    convert hx.fun_mul hx using 1
    · ext s; ring
    · ring
  have hy2 : HasDerivAt (fun s : ℝ ↦ (y s) ^ 2)
      (2 * y t * (nonzeroSumAdvectionField γ (x t, y t)).2) t := by
    convert hy.fun_mul hy using 1
    · ext s; ring
    · ring
  have hlm : HasDerivAt (fun s : ℝ ↦ (x s - (1 - γ)) ^ 2 + (y s) ^ 2)
      (2 * (x t - (1 - γ)) * (nonzeroSumAdvectionField γ (x t, y t)).1 +
        2 * y t * (nonzeroSumAdvectionField γ (x t, y t)).2) t := by
    have hsub := hx.sub_const (1 - γ)
    have hsq : HasDerivAt (fun s : ℝ ↦ (x s - (1 - γ)) ^ 2)
        (2 * (x t - (1 - γ)) * (nonzeroSumAdvectionField γ (x t, y t)).1) t := by
      convert hsub.fun_mul hsub using 1
      · ext s; ring
      · ring
    exact hsq.add hy2
  have hlp : HasDerivAt (fun s : ℝ ↦ (x s + γ) ^ 2 + (y s) ^ 2)
      (2 * (x t + γ) * (nonzeroSumAdvectionField γ (x t, y t)).1 +
        2 * y t * (nonzeroSumAdvectionField γ (x t, y t)).2) t := by
    have hadd := hx.add_const γ
    have hsq : HasDerivAt (fun s : ℝ ↦ (x s + γ) ^ 2)
        (2 * (x t + γ) * (nonzeroSumAdvectionField γ (x t, y t)).1) t := by
      convert hadd.fun_mul hadd using 1
      · ext s; ring
      · ring
    exact hsq.add hy2
  have hcomb := (((hlm.log h₁).const_mul γ).add ((hlp.log h₂).const_mul (1 - γ))).sub (hx2.add hy2)
  have hfun : (fun s : ℝ ↦ nonzeroSumStream γ (x s) (y s)) =
      fun s : ℝ ↦ -(1 / 2 : ℝ) * (γ * Real.log ((x s - (1 - γ)) ^ 2 + (y s) ^ 2) +
        (1 - γ) * Real.log ((x s + γ) ^ 2 + (y s) ^ 2) - ((x s) ^ 2 + (y s) ^ 2)) := by
    ext s
    rw [nonzeroSumStream_def]
  rw [hfun]
  convert hcomb.const_mul (-(1 / 2 : ℝ)) using 1
  rw [nonzeroSumAdvectionField_def]
  set lm := (x t - (1 - γ)) ^ 2 + (y t) ^ 2
  set lp := (x t + γ) ^ 2 + (y t) ^ 2
  field_simp [h₁, h₂]
  ring

/-- Conservation of the modified stream function $\widetilde{\psi}(x(t), y(t))$ along any
trajectory of `nonzeroSumAdvectionField γ` away from $(1 - \gamma, 0)$ and $(-\gamma, 0)$
(`RSPA_Author_tex.tex:580`). -/
theorem hasDerivAt_nonzeroSumModStream_along {γ : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (nonzeroSumAdvectionField γ (x t, y t)).1 t)
    (hy : HasDerivAt y (nonzeroSumAdvectionField γ (x t, y t)).2 t)
    (h₁ : (x t - (1 - γ)) ^ 2 + (y t) ^ 2 ≠ 0)
    (h₂ : (x t + γ) ^ 2 + (y t) ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ nonzeroSumModStream γ (x s) (y s)) 0 t := by
  have hx2 : HasDerivAt (fun s : ℝ ↦ (x s) ^ 2)
      (2 * x t * (nonzeroSumAdvectionField γ (x t, y t)).1) t := by
    convert hx.fun_mul hx using 1
    · ext s; ring
    · ring
  have hy2 : HasDerivAt (fun s : ℝ ↦ (y s) ^ 2)
      (2 * y t * (nonzeroSumAdvectionField γ (x t, y t)).2) t := by
    convert hy.fun_mul hy using 1
    · ext s; ring
    · ring
  have hlm : HasDerivAt (fun s : ℝ ↦ (x s - (1 - γ)) ^ 2 + (y s) ^ 2)
      (2 * (x t - (1 - γ)) * (nonzeroSumAdvectionField γ (x t, y t)).1 +
        2 * y t * (nonzeroSumAdvectionField γ (x t, y t)).2) t := by
    have hsub := hx.sub_const (1 - γ)
    have hsq : HasDerivAt (fun s : ℝ ↦ (x s - (1 - γ)) ^ 2)
        (2 * (x t - (1 - γ)) * (nonzeroSumAdvectionField γ (x t, y t)).1) t := by
      convert hsub.fun_mul hsub using 1
      · ext s; ring
      · ring
    exact hsq.add hy2
  have hlp : HasDerivAt (fun s : ℝ ↦ (x s + γ) ^ 2 + (y s) ^ 2)
      (2 * (x t + γ) * (nonzeroSumAdvectionField γ (x t, y t)).1 +
        2 * y t * (nonzeroSumAdvectionField γ (x t, y t)).2) t := by
    have hadd := hx.add_const γ
    have hsq : HasDerivAt (fun s : ℝ ↦ (x s + γ) ^ 2)
        (2 * (x t + γ) * (nonzeroSumAdvectionField γ (x t, y t)).1) t := by
      convert hadd.fun_mul hadd using 1
      · ext s; ring
      · ring
    exact hsq.add hy2
  have hr1 := hlm.rpow_const (p := γ) (Or.inl h₁)
  have hr2 := hlp.rpow_const (p := 1 - γ) (Or.inl h₂)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-((x s) ^ 2 + (y s) ^ 2)))
      (Real.exp (-((x t) ^ 2 + (y t) ^ 2)) *
        (-(2 * x t * (nonzeroSumAdvectionField γ (x t, y t)).1 +
          2 * y t * (nonzeroSumAdvectionField γ (x t, y t)).2))) t :=
    (hx2.add hy2).neg.exp
  have hprod := (hr1.fun_mul hr2).fun_mul hexp
  have hfun : (fun s : ℝ ↦ nonzeroSumModStream γ (x s) (y s)) =
      fun s : ℝ ↦ (((x s - (1 - γ)) ^ 2 + (y s) ^ 2) ^ γ) *
        (((x s + γ) ^ 2 + (y s) ^ 2) ^ (1 - γ)) * Real.exp (-((x s) ^ 2 + (y s) ^ 2)) := by
    ext s
    rw [nonzeroSumModStream_def]
  rw [hfun]
  convert hprod using 1
  set lm := (x t - (1 - γ)) ^ 2 + (y t) ^ 2
  set lp := (x t + γ) ^ 2 + (y t) ^ 2
  have hpow1 : lm ^ γ = lm ^ (γ - 1) * lm := by
    rw [← Real.rpow_add_one h₁, sub_add_cancel]
  have hpow2 : lp ^ (1 - γ) = lp ^ (1 - γ - 1) * lp := by
    rw [← Real.rpow_add_one h₂, sub_add_cancel]
  rw [hpow1, hpow2, nonzeroSumAdvectionField_def]
  set vx := -γ * y t / lm - (1 - γ) * y t / lp + y t
  set vy := (x t - (1 - γ)) * γ / lm + (1 - γ) * (x t + γ) / lp - x t
  set dlm := 2 * (x t - (1 - γ)) * vx + 2 * y t * vy
  set dlp := 2 * (x t + γ) * vx + 2 * y t * vy
  set dr2 := 2 * x t * vx + 2 * y t * vy
  have hfac :
      (dlm * γ * lm ^ (γ - 1) * (lp ^ (1 - γ - 1) * lp) +
          lm ^ (γ - 1) * lm * (dlp * (1 - γ) * lp ^ (1 - γ - 1))) *
        Real.exp (-((x t) ^ 2 + (y t) ^ 2)) +
      lm ^ (γ - 1) * lm * (lp ^ (1 - γ - 1) * lp) *
        (Real.exp (-((x t) ^ 2 + (y t) ^ 2)) * (-dr2)) =
      lm ^ (γ - 1) * lp ^ (1 - γ - 1) * Real.exp (-((x t) ^ 2 + (y t) ^ 2)) *
        (γ * dlm * lp + (1 - γ) * dlp * lm - lm * lp * dr2) := by
    ring
  rw [hfac]
  have hcancel : γ * dlm * lp + (1 - γ) * dlp * lm - lm * lp * dr2 = 0 := by
    dsimp [dlm, dlp, dr2, vx, vy]
    field_simp [h₁, h₂]
    ring
  rw [hcancel, mul_zero]

/-- In the symmetric equal-circulation case $\gamma = 1/2$, $\widetilde{\psi}_{1/2}(x, y)$ takes the
deformed Cassini-oval form $\sqrt{((x - 1/2)^2 + y^2)((x + 1/2)^2 + y^2)}\,e^{-(x^2 + y^2)}$
(`RSPA_Author_tex.tex:585`). -/
theorem nonzeroSumModStream_half (x y : ℝ) :
    nonzeroSumModStream (1 / 2) x y =
      Real.sqrt (((x - 1 / 2) ^ 2 + y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2)) *
        Real.exp (-(x ^ 2 + y ^ 2)) := by
  rw [nonzeroSumModStream_def]
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have ha : 0 ≤ (x - 1 / 2) ^ 2 + y ^ 2 := by positivity
  rw [h1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul ha]

/-- Reflection symmetry $\widetilde{\psi}_{1/2}(-x, y) = \widetilde{\psi}_{1/2}(x, y)$ across the
imaginary axis (`RSPA_Author_tex.tex:585`). -/
lemma nonzeroSumModStream_half_neg_left (x y : ℝ) :
    nonzeroSumModStream (1 / 2) (-x) y = nonzeroSumModStream (1 / 2) x y := by
  rw [nonzeroSumModStream_half, nonzeroSumModStream_half]
  have hsq : ((-x - 1 / 2) ^ 2 + y ^ 2) * ((-x + 1 / 2) ^ 2 + y ^ 2) =
      ((x - 1 / 2) ^ 2 + y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2) := by
    ring
  have hexp : -((-x) ^ 2 + y ^ 2) = -(x ^ 2 + y ^ 2) := by ring
  rw [hsq, hexp]

/-- Reflection symmetry $\widetilde{\psi}_{1/2}(x, -y) = \widetilde{\psi}_{1/2}(x, y)$ across the
real axis (`RSPA_Author_tex.tex:585`). -/
lemma nonzeroSumModStream_half_neg_right (x y : ℝ) :
    nonzeroSumModStream (1 / 2) x (-y) = nonzeroSumModStream (1 / 2) x y := by
  rw [nonzeroSumModStream_half, nonzeroSumModStream_half]
  have hsq : ((x - 1 / 2) ^ 2 + (-y) ^ 2) * ((x + 1 / 2) ^ 2 + (-y) ^ 2) =
      ((x - 1 / 2) ^ 2 + y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2) := by
    ring
  have hexp : -(x ^ 2 + (-y) ^ 2) = -(x ^ 2 + y ^ 2) := by ring
  rw [hsq, hexp]

/-- Value $\widetilde{\psi}_{1/2}(0, 0) = 1/4$ at the middle collinear saddle stagnation point
$(0, 0)$ for $\gamma = 1/2$. -/
lemma nonzeroSumModStream_half_origin :
    nonzeroSumModStream (1 / 2) 0 0 = 1 / 4 := by
  rw [nonzeroSumModStream_half]
  have hq : ((0 - 1 / 2 : ℝ) ^ 2 + 0 ^ 2) * ((0 + 1 / 2 : ℝ) ^ 2 + 0 ^ 2) = (1 / 4) ^ 2 := by
    norm_num
  rw [hq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Separatrix level value $\widetilde{\psi}_\gamma(p_3) = e^{-(1 - \gamma + \gamma^2)}$ at the
upper off-axis stagnation point $p_3 = (\frac{1 - 2\gamma}{2}, \frac{\sqrt{3}}{2})$
(`RSPA_Author_tex.tex:587`). -/
theorem nonzeroSumModStream_offAxis_pos (γ : ℝ) :
    nonzeroSumModStream γ ((1 - 2 * γ) / 2) (√3 / 2) =
      Real.exp (-(1 - γ + γ ^ 2)) := by
  rw [nonzeroSumModStream_def]
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 - (1 - γ)) ^ 2 + (√3 / 2) ^ 2
        = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  have h2 : ((1 - 2 * γ) / 2 + γ) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    calc
      ((1 - 2 * γ) / 2 + γ) ^ 2 + (√3 / 2) ^ 2
        = 1 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq3]; norm_num
  have hr2 : ((1 - 2 * γ) / 2) ^ 2 + (√3 / 2) ^ 2 = 1 - γ + γ ^ 2 := by
    calc
      ((1 - 2 * γ) / 2) ^ 2 + (√3 / 2) ^ 2
        = 1 / 4 - γ + γ ^ 2 + (√3) ^ 2 / 4 := by ring
      _ = 1 - γ + γ ^ 2 := by rw [hsq3]; ring
  rw [h1, h2, hr2, Real.one_rpow, Real.one_rpow, one_mul, one_mul]

/-- Separatrix level value $\widetilde{\psi}_\gamma(p_4) = e^{-(1 - \gamma + \gamma^2)}$ at the
lower off-axis stagnation point $p_4 = (\frac{1 - 2\gamma}{2}, -\frac{\sqrt{3}}{2})$
(`RSPA_Author_tex.tex:587`). -/
theorem nonzeroSumModStream_offAxis_neg (γ : ℝ) :
    nonzeroSumModStream γ ((1 - 2 * γ) / 2) (-(√3 / 2)) =
      Real.exp (-(1 - γ + γ ^ 2)) := by
  have hsym : nonzeroSumModStream γ ((1 - 2 * γ) / 2) (-(√3 / 2)) =
      nonzeroSumModStream γ ((1 - 2 * γ) / 2) (√3 / 2) := by
    simp only [nonzeroSumModStream_def, neg_sq]
  rw [hsym, nonzeroSumModStream_offAxis_pos]

/-- Exact decomposition of the time-rescaled velocity field $\frac{1}{\gamma} F_\gamma$ under
midpoint centering $X = x - (\frac{1}{2} - \gamma)$ placing the vortices at $(\pm 1/2, 0)$
(`RSPA_Author_tex.tex`, Section 3, line 651). -/
lemma nonzeroSumAdvectionField_shift {γ : ℝ} (hγ : γ ≠ 0) (X Y : ℝ) :
    (1 / γ) • nonzeroSumAdvectionField γ (1 / 2 - γ + X, Y) =
      ((-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2)) +
          (-Y / ((X + 1 / 2) ^ 2 + Y ^ 2) + Y) * γ⁻¹,
        ((X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
            (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1) +
          ((X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) - 1 / 2 - X) * γ⁻¹) := by
  rw [nonzeroSumAdvectionField_def]
  have hn : 1 / 2 - γ + X - (1 - γ) = X - 1 / 2 := by ring
  have hp : 1 / 2 - γ + X + γ = X + 1 / 2 := by ring
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, hn, hp]
    field_simp [hγ]
    ring
  · simp only [Prod.smul_snd, smul_eq_mul, hn, hp]
    field_simp [hγ]
    ring

/-- The limiting $\gamma \to \pm\infty$ vector field coincides with the $90^\circ$-rotated
zero-total-circulation field $(X, Y) \mapsto (-Y, X)$ (`zeroSumField (-Y, X)`). -/
lemma rotated_zeroSumField_eq (X Y : ℝ) :
    (-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2),
      (X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
        (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1) =
    ((zeroSumField (-Y, X)).2, -(zeroSumField (-Y, X)).1) := by
  rw [zeroSumField_def]
  have hd1 : (-Y) ^ 2 + (X - 1 / 2) ^ 2 = (X - 1 / 2) ^ 2 + Y ^ 2 := by ring
  have hd2 : (-Y) ^ 2 + (X + 1 / 2) ^ 2 = (X + 1 / 2) ^ 2 + Y ^ 2 := by ring
  ext <;> simp only [hd1, hd2] <;> ring

/-- Asymptotic convergence of the time-rescaled velocity field $\frac{1}{\gamma} F_\gamma$ as
$\gamma \to +\infty$ ($\Gamma_1 + \Gamma_2 \to 0$) to the $90^\circ$-rotated zero-circulation
vector field (`RSPA_Author_tex.tex`, Section 3, line 651). -/
theorem tendsto_nonzeroSumAdvectionField_atTop (X Y : ℝ) :
    Tendsto (fun γ : ℝ ↦ (1 / γ) • nonzeroSumAdvectionField γ (1 / 2 - γ + X, Y))
      atTop
      (𝓝 (-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2),
        (X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
          (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1)) := by
  have h1 : Tendsto (fun γ : ℝ ↦
      (-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2)) +
        (-Y / ((X + 1 / 2) ^ 2 + Y ^ 2) + Y) * γ⁻¹) atTop
      (𝓝 (-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2))) := by
    simpa using (tendsto_const_nhds (x := -Y / ((X - 1 / 2) ^ 2 + Y ^ 2) +
      Y / ((X + 1 / 2) ^ 2 + Y ^ 2))).add
      ((tendsto_const_nhds (x := -Y / ((X + 1 / 2) ^ 2 + Y ^ 2) + Y)).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have h2 : Tendsto (fun γ : ℝ ↦
      ((X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
          (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1) +
        ((X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) - 1 / 2 - X) * γ⁻¹) atTop
      (𝓝 ((X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
        (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1)) := by
    simpa using (tendsto_const_nhds (x := (X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
      (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1)).add
      ((tendsto_const_nhds (x := (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) - 1 / 2 - X)).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  refine (h1.prodMk_nhds h2).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with γ hγ
  exact (nonzeroSumAdvectionField_shift hγ X Y).symm

/-- Asymptotic convergence of the time-rescaled velocity field $\frac{1}{\gamma} F_\gamma$ as
$\gamma \to -\infty$ ($\Gamma_1 + \Gamma_2 \to 0$) to the $90^\circ$-rotated zero-circulation
vector field (`RSPA_Author_tex.tex`, Section 3, line 651). -/
theorem tendsto_nonzeroSumAdvectionField_atBot (X Y : ℝ) :
    Tendsto (fun γ : ℝ ↦ (1 / γ) • nonzeroSumAdvectionField γ (1 / 2 - γ + X, Y))
      atBot
      (𝓝 (-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2),
        (X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
          (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1)) := by
  have h1 : Tendsto (fun γ : ℝ ↦
      (-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2)) +
        (-Y / ((X + 1 / 2) ^ 2 + Y ^ 2) + Y) * γ⁻¹) atBot
      (𝓝 (-Y / ((X - 1 / 2) ^ 2 + Y ^ 2) + Y / ((X + 1 / 2) ^ 2 + Y ^ 2))) := by
    simpa using (tendsto_const_nhds (x := -Y / ((X - 1 / 2) ^ 2 + Y ^ 2) +
      Y / ((X + 1 / 2) ^ 2 + Y ^ 2))).add
      ((tendsto_const_nhds (x := -Y / ((X + 1 / 2) ^ 2 + Y ^ 2) + Y)).mul
        (tendsto_inv_atBot_zero (𝕜 := ℝ)))
  have h2 : Tendsto (fun γ : ℝ ↦
      ((X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
          (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1) +
        ((X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) - 1 / 2 - X) * γ⁻¹) atBot
      (𝓝 ((X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
        (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1)) := by
    simpa using (tendsto_const_nhds (x := (X - 1 / 2) / ((X - 1 / 2) ^ 2 + Y ^ 2) -
      (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) + 1)).add
      ((tendsto_const_nhds (x := (X + 1 / 2) / ((X + 1 / 2) ^ 2 + Y ^ 2) - 1 / 2 - X)).mul
        (tendsto_inv_atBot_zero (𝕜 := ℝ)))
  refine (h1.prodMk_nhds h2).congr' ?_
  filter_upwards [eventually_ne_atBot (0 : ℝ)] with γ hγ
  exact (nonzeroSumAdvectionField_shift hγ X Y).symm

/-- Exact factorization of $\widetilde{\psi}_\gamma(\frac{1}{2} - \gamma + X, Y)
e^{\gamma^2 - \gamma + 1/4}$ away from the two vortices $(\pm 1/2, 0)$. -/
lemma nonzeroSumModStream_shift_mul_exp {γ X Y : ℝ}
    (ha : 0 < (X - 1 / 2) ^ 2 + Y ^ 2) (hb : 0 < (X + 1 / 2) ^ 2 + Y ^ 2) :
    nonzeroSumModStream γ (1 / 2 - γ + X) Y * Real.exp (γ ^ 2 - γ + 1 / 4) =
      (((X - 1 / 2) ^ 2 + Y ^ 2) * ((X + 1 / 2) ^ 2 + Y ^ 2)⁻¹ * Real.exp (2 * X)) ^ γ *
        (((X + 1 / 2) ^ 2 + Y ^ 2) * Real.exp (-(X + X ^ 2 + Y ^ 2))) := by
  rw [nonzeroSumModStream_def]
  have hd1 : (1 / 2 - γ + X - (1 - γ)) ^ 2 + Y ^ 2 = (X - 1 / 2) ^ 2 + Y ^ 2 := by ring
  have hd2 : (1 / 2 - γ + X + γ) ^ 2 + Y ^ 2 = (X + 1 / 2) ^ 2 + Y ^ 2 := by ring
  have hexp : -((1 / 2 - γ + X) ^ 2 + Y ^ 2) + (γ ^ 2 - γ + 1 / 4) =
      2 * X * γ + -(X + X ^ 2 + Y ^ 2) := by
    ring
  rw [hd1, hd2, mul_assoc, mul_assoc, ← Real.exp_add, hexp, Real.exp_add]
  set a := (X - 1 / 2) ^ 2 + Y ^ 2
  set b := (X + 1 / 2) ^ 2 + Y ^ 2
  have hb_inv : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
  have hexp_pos : 0 ≤ Real.exp (2 * X) := (Real.exp_pos _).le
  rw [Real.mul_rpow (mul_nonneg ha.le hb_inv) hexp_pos, Real.mul_rpow ha.le hb_inv,
    Real.inv_rpow hb.le, ← Real.exp_mul, Real.rpow_sub hb, Real.rpow_one, div_eq_mul_inv]
  ring

/-- Asymptotic convergence as $\gamma \to +\infty$ of the $\frac{1}{\gamma}$-renormalized
modified stream function to the rotated zero-circulation modified stream function
`zeroSumModStream (-Y) X` (`RSPA_Author_tex.tex`, Section 3, line 651). -/
theorem tendsto_nonzeroSumModStream_atTop {X Y : ℝ}
    (ha : 0 < (X - 1 / 2) ^ 2 + Y ^ 2) (hb : 0 < (X + 1 / 2) ^ 2 + Y ^ 2) :
    Tendsto
      (fun γ : ℝ ↦
        (nonzeroSumModStream γ (1 / 2 - γ + X) Y * Real.exp (γ ^ 2 - γ + 1 / 4)) ^ (1 / γ))
      atTop
      (𝓝 (((X - 1 / 2) ^ 2 + Y ^ 2) * ((X + 1 / 2) ^ 2 + Y ^ 2)⁻¹ * Real.exp (2 * X))) := by
  set a := (X - 1 / 2) ^ 2 + Y ^ 2
  set b := (X + 1 / 2) ^ 2 + Y ^ 2
  set L := a * b⁻¹ * Real.exp (2 * X)
  set C := b * Real.exp (-(X + X ^ 2 + Y ^ 2))
  have hL : 0 < L := mul_pos (mul_pos ha (inv_pos.mpr hb)) (Real.exp_pos _)
  have hC : 0 < C := mul_pos hb (Real.exp_pos _)
  have hlim : Tendsto (fun γ : ℝ ↦ L * C ^ γ⁻¹) atTop (𝓝 L) := by
    have hpow : Tendsto (fun γ : ℝ ↦ C ^ γ⁻¹) atTop (𝓝 (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [Real.rpow_zero] at hpow
    simpa using (tendsto_const_nhds (x := L)).mul hpow
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [nonzeroSumModStream_shift_mul_exp ha hb]
  change L * C ^ γ⁻¹ = (L ^ γ * C) ^ (1 / γ)
  rw [one_div, Real.mul_rpow (Real.rpow_nonneg hL.le γ) hC.le,
    ← Real.rpow_mul hL.le, mul_inv_cancel₀ hγ.ne', Real.rpow_one]

/-- Asymptotic convergence as $\gamma \to -\infty$ of the $\frac{1}{\gamma}$-renormalized
modified stream function to the rotated zero-circulation modified stream function
`zeroSumModStream (-Y) X` (`RSPA_Author_tex.tex`, Section 3, line 651). -/
theorem tendsto_nonzeroSumModStream_atBot {X Y : ℝ}
    (ha : 0 < (X - 1 / 2) ^ 2 + Y ^ 2) (hb : 0 < (X + 1 / 2) ^ 2 + Y ^ 2) :
    Tendsto
      (fun γ : ℝ ↦
        (nonzeroSumModStream γ (1 / 2 - γ + X) Y * Real.exp (γ ^ 2 - γ + 1 / 4)) ^ (1 / γ))
      atBot
      (𝓝 (((X - 1 / 2) ^ 2 + Y ^ 2) * ((X + 1 / 2) ^ 2 + Y ^ 2)⁻¹ * Real.exp (2 * X))) := by
  set a := (X - 1 / 2) ^ 2 + Y ^ 2
  set b := (X + 1 / 2) ^ 2 + Y ^ 2
  set L := a * b⁻¹ * Real.exp (2 * X)
  set C := b * Real.exp (-(X + X ^ 2 + Y ^ 2))
  have hL : 0 < L := mul_pos (mul_pos ha (inv_pos.mpr hb)) (Real.exp_pos _)
  have hC : 0 < C := mul_pos hb (Real.exp_pos _)
  have hlim : Tendsto (fun γ : ℝ ↦ L * C ^ γ⁻¹) atBot (𝓝 L) := by
    have hpow : Tendsto (fun γ : ℝ ↦ C ^ γ⁻¹) atBot (𝓝 (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp (tendsto_inv_atBot_zero (𝕜 := ℝ))
    rw [Real.rpow_zero] at hpow
    simpa using (tendsto_const_nhds (x := L)).mul hpow
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with γ hγ
  rw [nonzeroSumModStream_shift_mul_exp ha hb]
  change L * C ^ γ⁻¹ = (L ^ γ * C) ^ (1 / γ)
  rw [one_div, Real.mul_rpow (Real.rpow_nonneg hL.le γ) hC.le,
    ← Real.rpow_mul hL.le, mul_inv_cancel₀ hγ.ne, Real.rpow_one]

/-- Identification of the $\gamma \to \pm\infty$ limiting modified stream function with
`zeroSumModStream (-Y) X`. -/
lemma limiting_modStream_eq_zeroSumModStream (X Y : ℝ) :
    ((X - 1 / 2) ^ 2 + Y ^ 2) * ((X + 1 / 2) ^ 2 + Y ^ 2)⁻¹ * Real.exp (2 * X) =
      zeroSumModStream (-Y) X := by
  rw [zeroSumModStream_def]
  have hd1 : (-Y) ^ 2 + (X - 1 / 2) ^ 2 = (X - 1 / 2) ^ 2 + Y ^ 2 := by ring
  have hd2 : (-Y) ^ 2 + (X + 1 / 2) ^ 2 = (X + 1 / 2) ^ 2 + Y ^ 2 := by ring
  rw [hd1, hd2]

end Papers.arxiv_2307_13478
