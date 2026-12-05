module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_05765.GammaTrapezoid
public import Papers.arxiv_2306_05765.PerturbedSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Principal Averaged ODE Integration and Step-by-Step Near-Separatrix Estimates

Formalization of Sections 3.2(a)–(d) and 3.4(a)–(d) of Anatoly Neishtadt, "On change of slow
variables at crossing the separatrices" (`arXiv:2306.05765`), establishing in Lean with
standard Lean axioms:

1. **Principal averaged ODE trajectories and Steps (a), (c), (d)** (Sections 3.2, 3.4):
   exact integration of `outerAvgField` and `innerAvgField` via `outerStepA` and `innerStepA`,
   separatrix limits as $h \to 0^\pm$, period cancellations (`approxPeriod_mul_outerAvgUh1`,
   `approxPeriod_mul_innerAvgUh1`), `HasDerivAt` linearizations (`outerAvgZ_linearization`,
   `innerAvgZ_linearization`), and $O(1 / |\ln|h_N||)$ bounds for Steps (c) and (d).
2. **Round-by-round trapezoidal remainders (Step b)** (Sections 3.2, 3.4):
   exact reductions of `outerAvgDeltaZ - outerDiscreteDeltaZ` and `innerAvgDeltaZ -
   innerDiscreteDeltaZ` to `doubleLoopTrapSum` and `singleLoopTrapSum` with $O(1 / N)$ bounds.

## Main declarations

- `Papers.arxiv_2306_05765.outerAvgField`, `innerAvgField`, `outerStepA`, `innerStepA`,
  `outerAvgField_integral_eq`, `innerAvgField_integral_eq`: principal averaged ODEs and integration.
- `Papers.arxiv_2306_05765.outerStepC`, `innerStepC`, `outerAvgZ_linearization`,
  `innerAvgZ_linearization`: Step (c) period cancellations and `HasDerivAt` linearizations.
- `Papers.arxiv_2306_05765.outerHGrid`, `outerDiscreteDeltaZ`, `outerAvgDeltaZ`,
  `sum_outerAvgDeltaZ_sub_discrete_eq`, `norm_outerStepB_sub_limit_le`, `tendsto_outerStepB`,
  `innerHGrid`, `innerDiscreteDeltaZ`, `innerAvgDeltaZ`, `sum_innerAvgDeltaZ_sub_discrete_eq`,
  `norm_innerStepB_sub_limit_le`, `tendsto_innerStepB`: Step (b) trapezoidal reductions.

## Source correspondence

From `slow_jump.tex`, Section 3:
- Section 3.2(a)–(d): `outerAvgField`, `outerStepA`, `outerHGrid`,
  `outerDiscreteDeltaZ`, `outerAvgDeltaZ`, `outerStepC`, `outerAvgZ_linearization`.
- Section 3.4(a)–(d): `innerAvgField`, `innerStepA`, `innerHGrid`,
  `innerDiscreteDeltaZ`, `innerAvgDeltaZ`, `innerStepC`, `innerAvgZ_linearization`.

## Formalization Notes

- Section 3.2(b): extra factor $a$ inside the trapezoidal bracket is corrected in
  `outerDiscreteDeltaZ` (see `README.md#formalization-notes`).
- Minor typographical misprint ($h = h_0$ for $h = h_0'$ in Section 3.4(a)) is corrected directly
  in `innerStepA`.
-/

@[expose] public section

namespace Papers.arxiv_2306_05765

open Filter Topology Set intervalIntegral

/-! ### Principal averaged ODE trajectories and Step (a) -/

section PrincipalAveragedODE

variable {d : ℕ}

/-- Principal averaged vector field in the outer domain $G_3$:
$(\dot{\hat h}, \dot{\hat z}) = (-\varepsilon\Theta_3 / T, \varepsilon(f_{z,C} + A_3 / T))$. -/
noncomputable def outerAvgField (ε a b₃ Θ₃ : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (-ε * Θ₃ / approxPeriod (2 * a) b₃ w.1, ε • (fzC + (1 / approxPeriod (2 * a) b₃ w.1) • A₃))

/-- Definitional equality for `outerAvgField`. -/
lemma outerAvgField_def (ε a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) :
    outerAvgField ε a b₃ Θ₃ fzC A₃ = fun w ↦
      (-ε * Θ₃ / approxPeriod (2 * a) b₃ w.1,
        ε • (fzC + (1 / approxPeriod (2 * a) b₃ w.1) • A₃)) := rfl

/-- Pointwise evaluation of `outerAvgField`. -/
@[simp, grind =]
lemma outerAvgField_apply (ε a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    outerAvgField ε a b₃ Θ₃ fzC A₃ w =
      (-ε * Θ₃ / approxPeriod (2 * a) b₃ w.1,
        ε • (fzC + (1 / approxPeriod (2 * a) b₃ w.1) • A₃)) := rfl

/-- Principal averaged vector field in an inner domain $G_i$ ($i = 1, 2$):
$(\dot{\hat h}, \dot{\hat z}) = (-\varepsilon\Theta_i / T, \varepsilon(f_{z,C} + A_i / T))$. -/
noncomputable def innerAvgField (ε a bᵢ Θᵢ : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (-ε * Θᵢ / approxPeriod a bᵢ w.1, ε • (fzC + (1 / approxPeriod a bᵢ w.1) • Aᵢ))

/-- Definitional equality for `innerAvgField`. -/
lemma innerAvgField_def (ε a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) :
    innerAvgField ε a bᵢ Θᵢ fzC Aᵢ = fun w ↦
      (-ε * Θᵢ / approxPeriod a bᵢ w.1, ε • (fzC + (1 / approxPeriod a bᵢ w.1) • Aᵢ)) := rfl

/-- Pointwise evaluation of `innerAvgField`. -/
@[simp, grind =]
lemma innerAvgField_apply (ε a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (w : ℝ × EuclideanSpace ℝ (Fin d)) :
    innerAvgField ε a bᵢ Θᵢ fzC Aᵢ w =
      (-ε * Θᵢ / approxPeriod a bᵢ w.1, ε • (fzC + (1 / approxPeriod a bᵢ w.1) • Aᵢ)) := rfl

/-- Outer ($G_3$) Step (a) principal averaged slow-variable displacement from $h = 0$ to $h_0 > 0$:
$-\frac{1}{\Theta_3}((-2a(h_0\ln h_0 - h_0) + b_3 h_0) f_{z,C} + h_0 A_3)$. -/
noncomputable def outerStepA (a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    (h₀ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-(1 / Θ₃)) • ((-2 * a * (h₀ * Real.log h₀ - h₀) + b₃ * h₀) • fzC + h₀ • A₃)

/-- Definitional equality for `outerStepA`. -/
lemma outerStepA_def (a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) :
    outerStepA a b₃ Θ₃ fzC A₃ = fun h₀ ↦
      (-(1 / Θ₃)) • ((-2 * a * (h₀ * Real.log h₀ - h₀) + b₃ * h₀) • fzC + h₀ • A₃) := rfl

/-- Pointwise evaluation of `outerStepA`. -/
@[simp, grind =]
lemma outerStepA_apply (a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) (h₀ : ℝ) :
    outerStepA a b₃ Θ₃ fzC A₃ h₀ =
      (-(1 / Θ₃)) • ((-2 * a * (h₀ * Real.log h₀ - h₀) + b₃ * h₀) • fzC + h₀ • A₃) := rfl

/-- Inner ($G_i$) Step (a) principal averaged slow-variable displacement from $h = 0$ to
$h_0' < 0$: $-\frac{1}{\Theta_i}((-a(h_0'\ln|h_0'| - h_0') + b_i h_0') f_{z,C} + h_0' A_i)$. -/
noncomputable def innerStepA (a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (h₀' : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-(1 / Θᵢ)) • ((-a * (h₀' * Real.log |h₀'| - h₀') + bᵢ * h₀') • fzC + h₀' • Aᵢ)

/-- Definitional equality for `innerStepA`. -/
lemma innerStepA_def (a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) :
    innerStepA a bᵢ Θᵢ fzC Aᵢ = fun h₀' ↦
      (-(1 / Θᵢ)) • ((-a * (h₀' * Real.log |h₀'| - h₀') + bᵢ * h₀') • fzC + h₀' • Aᵢ) := rfl

/-- Pointwise evaluation of `innerStepA`. -/
@[simp, grind =]
lemma innerStepA_apply (a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (h₀' : ℝ) :
    innerStepA a bᵢ Θᵢ fzC Aᵢ h₀' =
      (-(1 / Θᵢ)) • ((-a * (h₀' * Real.log |h₀'| - h₀') + bᵢ * h₀') • fzC + h₀' • Aᵢ) := rfl

private lemma hasDerivAt_mul_log_sub {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (Real.log h) h := by
  have hd : HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (1 * Real.log h + h * h⁻¹ - 1) h :=
    ((hasDerivAt_id h).mul (Real.hasDerivAt_log hh)).sub (hasDerivAt_id h)
  exact hd.congr_deriv (by rw [mul_inv_cancel₀ hh]; ring)

private lemma hasDerivAt_mul_log_abs_sub {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log |x| - x) (Real.log |h|) h := by
  have heq : (fun x : ℝ ↦ x * Real.log |x| - x) = (fun x : ℝ ↦ x * Real.log x - x) := by
    ext x; rw [Real.log_abs]
  rw [heq, Real.log_abs]; exact hasDerivAt_mul_log_sub hh

/-- Derivative of `outerStepA` at $h > 0$: $-\frac{1}{\Theta_3}(T(h) f_{z,C} + A_3)$. -/
lemma hasDerivAt_outerStepA (a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) :
    HasDerivAt (outerStepA a b₃ Θ₃ fzC A₃)
      ((-(1 / Θ₃)) • (approxPeriod (2 * a) b₃ h • fzC + A₃)) h := by
  have hcoeff : HasDerivAt (fun x : ℝ ↦ -2 * a * (x * Real.log x - x) + b₃ * x)
      (-2 * a * Real.log h + b₃) h :=
    (((hasDerivAt_mul_log_sub hh.ne').const_mul (-2 * a)).add
      ((hasDerivAt_id h).const_mul b₃)).congr_deriv (by ring)
  have hvec := (hcoeff.smul_const fzC).add ((hasDerivAt_id h).smul_const A₃)
  refine (hvec.const_smul (-(1 / Θ₃))).congr_deriv ?_
  rw [approxPeriod_of_pos (2 * a) b₃ hh, one_smul]; ring_nf

/-- Derivative of `innerStepA` at $h \neq 0$: $-\frac{1}{\Theta_i}(T(h) f_{z,C} + A_i)$. -/
lemma hasDerivAt_innerStepA (a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (innerStepA a bᵢ Θᵢ fzC Aᵢ)
      ((-(1 / Θᵢ)) • (approxPeriod a bᵢ h • fzC + Aᵢ)) h := by
  have hcoeff : HasDerivAt (fun x : ℝ ↦ -a * (x * Real.log |x| - x) + bᵢ * x)
      (-a * Real.log |h| + bᵢ) h :=
    (((hasDerivAt_mul_log_abs_sub hh).const_mul (-a)).add
      ((hasDerivAt_id h).const_mul bᵢ)).congr_deriv (by ring)
  have hvec := (hcoeff.smul_const fzC).add ((hasDerivAt_id h).smul_const Aᵢ)
  refine (hvec.const_smul (-(1 / Θᵢ))).congr_deriv ?_
  rw [approxPeriod_def, one_smul]

private lemma isConst_of_hasDerivWithinAt_zero_Icc {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ → V} {t₁ t₀ : ℝ}
    (hf : ∀ t ∈ Icc t₁ t₀, HasDerivWithinAt f 0 (Icc t₁ t₀) t)
    (ht₁ : t₁ ∈ Icc t₁ t₀) (ht₀ : t₀ ∈ Icc t₁ t₀) : f t₀ = f t₁ := by
  have hbound : ‖f t₀ - f t₁‖ ≤ 0 * ‖t₀ - t₁‖ :=
    (convex_Icc t₁ t₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs ↦ (hf s hs).hasFDerivWithinAt) (fun _ _ ↦ by simp) ht₁ ht₀
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound; exact hbound

/-- **Exact integration of the outer ($G_3$) principal averaged ODE** on `[t₁, t₀]`. -/
theorem outerAvgField_integral_eq {ε a b₃ Θ₃ t₁ t₀ : ℝ} {fzC A₃ : EuclideanSpace ℝ (Fin d)}
    {w : ℝ → ℝ × EuclideanSpace ℝ (Fin d)} (ht : t₁ ≤ t₀) (hΘ₃ : Θ₃ ≠ 0)
    (hw : ∀ t ∈ Icc t₁ t₀,
      HasDerivWithinAt w (outerAvgField ε a b₃ Θ₃ fzC A₃ (w t)) (Icc t₁ t₀) t)
    (hh : ∀ t ∈ Icc t₁ t₀, 0 < (w t).1)
    (hT : ∀ t ∈ Icc t₁ t₀, approxPeriod (2 * a) b₃ (w t).1 ≠ 0) :
    (w t₀).2 - (w t₁).2 =
      outerStepA a b₃ Θ₃ fzC A₃ (w t₀).1 - outerStepA a b₃ Θ₃ fzC A₃ (w t₁).1 := by
  have hg : ∀ t ∈ Icc t₁ t₀,
      HasDerivWithinAt (fun s ↦ (w s).2 - outerStepA a b₃ Θ₃ fzC A₃ (w s).1) 0 (Icc t₁ t₀) t := by
    intro t hmem
    have hwt := hw t hmem
    have hw1 : HasDerivWithinAt (fun s ↦ (w s).1)
        (outerAvgField ε a b₃ Θ₃ fzC A₃ (w t)).1 (Icc t₁ t₀) t :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivWithinAt
        t hwt
    have hw2 : HasDerivWithinAt (fun s ↦ (w s).2)
        (outerAvgField ε a b₃ Θ₃ fzC A₃ (w t)).2 (Icc t₁ t₀) t :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivWithinAt
        t hwt
    have hstep := (hasDerivAt_outerStepA a b₃ Θ₃ fzC A₃ (hh t hmem)).scomp_hasDerivWithinAt t hw1
    refine (hw2.sub hstep).congr_deriv ?_
    have hTt := hT t hmem
    ext k
    simp only [outerAvgField_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, PiLp.zero_apply]
    field_simp [hΘ₃, hTt]; ring
  exact sub_eq_sub_iff_sub_eq_sub.mp (isConst_of_hasDerivWithinAt_zero_Icc hg
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht))

/-- **Exact integration of the inner ($G_i$, $i = 1, 2$) principal averaged ODE** on `[t₁, t₀]`. -/
theorem innerAvgField_integral_eq {ε a bᵢ Θᵢ t₁ t₀ : ℝ} {fzC Aᵢ : EuclideanSpace ℝ (Fin d)}
    {w : ℝ → ℝ × EuclideanSpace ℝ (Fin d)} (ht : t₁ ≤ t₀) (hΘᵢ : Θᵢ ≠ 0)
    (hw : ∀ t ∈ Icc t₁ t₀,
      HasDerivWithinAt w (innerAvgField ε a bᵢ Θᵢ fzC Aᵢ (w t)) (Icc t₁ t₀) t)
    (hh : ∀ t ∈ Icc t₁ t₀, (w t).1 < 0)
    (hT : ∀ t ∈ Icc t₁ t₀, approxPeriod a bᵢ (w t).1 ≠ 0) :
    (w t₀).2 - (w t₁).2 =
      innerStepA a bᵢ Θᵢ fzC Aᵢ (w t₀).1 - innerStepA a bᵢ Θᵢ fzC Aᵢ (w t₁).1 := by
  have hg : ∀ t ∈ Icc t₁ t₀,
      HasDerivWithinAt (fun s ↦ (w s).2 - innerStepA a bᵢ Θᵢ fzC Aᵢ (w s).1) 0 (Icc t₁ t₀) t := by
    intro t hmem
    have hwt := hw t hmem
    have hw1 : HasDerivWithinAt (fun s ↦ (w s).1)
        (innerAvgField ε a bᵢ Θᵢ fzC Aᵢ (w t)).1 (Icc t₁ t₀) t :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivWithinAt
        t hwt
    have hw2 : HasDerivWithinAt (fun s ↦ (w s).2)
        (innerAvgField ε a bᵢ Θᵢ fzC Aᵢ (w t)).2 (Icc t₁ t₀) t :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivWithinAt
        t hwt
    have hstep :=
      (hasDerivAt_innerStepA a bᵢ Θᵢ fzC Aᵢ (hh t hmem).ne).scomp_hasDerivWithinAt t hw1
    refine (hw2.sub hstep).congr_deriv ?_
    have hTt := hT t hmem
    ext k
    simp only [innerAvgField_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, PiLp.zero_apply]
    field_simp [hΘᵢ, hTt]; ring
  exact sub_eq_sub_iff_sub_eq_sub.mp (isConst_of_hasDerivWithinAt_zero_Icc hg
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht))

/-- Separatrix limit `outerStepA h → 0` as $h \to 0^+$. -/
theorem tendsto_outerStepA_nhdsGT (a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (outerStepA a b₃ Θ₃ fzC A₃) (𝓝[>] 0) (𝓝 0) := by
  have hmul_log : Tendsto (fun h : ℝ ↦ h * Real.log h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt.tendsto
  have hcoeff : Tendsto (fun h : ℝ ↦ -2 * a * (h * Real.log h - h) + b₃ * h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hmul_log.sub hid).const_mul (-2 * a)).add (hid.const_mul b₃)
  simpa [outerStepA_def] using
    ((hcoeff.smul_const fzC).add (hid.smul_const A₃)).const_smul (-(1 / Θ₃))

/-- Separatrix limit `innerStepA h → 0` as $h \to 0^-$. -/
theorem tendsto_innerStepA_nhdsLT (a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (innerStepA a bᵢ Θᵢ fzC Aᵢ) (𝓝[<] 0) (𝓝 0) := by
  have h0 : Tendsto (fun h : ℝ ↦ h * Real.log h) (𝓝[<] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hmul_log : Tendsto (fun h : ℝ ↦ h * Real.log |h|) (𝓝[<] 0) (𝓝 0) :=
    h0.congr fun h ↦ by rw [Real.log_abs]
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[<] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt.tendsto
  have hcoeff : Tendsto (fun h : ℝ ↦ -a * (h * Real.log |h| - h) + bᵢ * h) (𝓝[<] 0) (𝓝 0) := by
    simpa using ((hmul_log.sub hid).const_mul (-a)).add (hid.const_mul bᵢ)
  simpa [innerStepA_def] using
    ((hcoeff.smul_const fzC).add (hid.smul_const Aᵢ)).const_smul (-(1 / Θᵢ))

/-- Exact evaluation of $\int_0^{h_0} (-2a\ln h + b_3)\,dh = -2a(h_0\ln h_0 - h_0) + b_3 h_0$
for $h_0 > 0$. -/
theorem integral_approxPeriod_outer (a b₃ : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    (∫ h in (0 : ℝ)..h₀, approxPeriod (2 * a) b₃ h) =
      -2 * a * (h₀ * Real.log h₀ - h₀) + b₃ * h₀ := by
  have hint : (∫ h in (0 : ℝ)..h₀, approxPeriod (2 * a) b₃ h) =
      ∫ h in (0 : ℝ)..h₀, ((-2 * a) * Real.log h + b₃) := by
    rw [intervalIntegral.integral_of_le hh₀.le, intervalIntegral.integral_of_le hh₀.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun h hh ↦ by
      rw [approxPeriod_of_pos (2 * a) b₃ hh.1]; ring
  rw [hint, intervalIntegral.integral_add
    (intervalIntegral.intervalIntegrable_log'.const_mul (-2 * a)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_log, intervalIntegral.integral_const]
  simp [smul_eq_mul]; ring

/-- Exact evaluation of $\int_0^{h_0'} (-a\ln|h| + b_i)\,dh = -a(h_0'\ln|h_0'| - h_0') +
b_i h_0'$ for $h_0' < 0$. -/
theorem integral_approxPeriod_inner (a bᵢ : ℝ) {h₀' : ℝ} (hh₀' : h₀' < 0) :
    (∫ h in (0 : ℝ)..h₀', approxPeriod a bᵢ h) =
      -a * (h₀' * Real.log |h₀'| - h₀') + bᵢ * h₀' := by
  have hint : (∫ h in (0 : ℝ)..h₀', approxPeriod a bᵢ h) =
      -(∫ h in (0 : ℝ)..(-h₀'), ((-a) * Real.log h + bᵢ)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -h₀')
      (approxPeriod a bᵢ)
    simp only [neg_neg, neg_zero] at hcomp
    rw [intervalIntegral.integral_symm h₀' 0, ← hcomp,
      intervalIntegral.integral_of_le (neg_pos.mpr hh₀').le,
      intervalIntegral.integral_of_le (neg_pos.mpr hh₀').le]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun h hh ↦ by
      rw [approxPeriod_of_neg a bᵢ (neg_lt_zero.mpr hh.1), neg_neg]
  have hlog : Real.log (-h₀') = Real.log |h₀'| := by rw [abs_of_neg hh₀']
  rw [hint, intervalIntegral.integral_add
    (intervalIntegral.intervalIntegrable_log'.const_mul (-a)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_log, intervalIntegral.integral_const, hlog]
  simp [smul_eq_mul]; ring

/-! ### Steps (c) and (d): exact period cancellations, linearizations, and limits -/

/-- Exact period cancellation in outer ($G_3$) Step (c) for $h > 0$. -/
theorem approxPeriod_mul_outerAvgUh1 (a b₁ b₂ b₃ Θ₁ Θ₂ d₃ : ℝ) {h : ℝ} (hh : 0 < h)
    (hden : approxPeriod (2 * a) b₃ h ≠ 0) :
    approxPeriod (2 * a) b₃ h * outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ h =
      -(a * Real.log h * (Θ₂ - Θ₁) / 2 + (Θ₁ * b₂ - Θ₂ * b₁) / 2 + d₃) := by
  rw [approxPeriod_of_pos (2 * a) b₃ hh, outerAvgUh1_def]
  have hden' : -2 * a * Real.log h + b₃ ≠ 0 := by
    simpa [approxPeriod_of_pos (2 * a) b₃ hh, mul_assoc] using hden
  rw [show -(2 * a) * Real.log h + b₃ = -2 * a * Real.log h + b₃ by ring]
  exact mul_div_cancel₀ _ hden'

/-- Exact period cancellation in inner ($G_i$) Step (c): $T(h)\,u_{h,1}(h) = -d_i$ for $h < 0$. -/
theorem approxPeriod_mul_innerAvgUh1 (a bᵢ dᵢ : ℝ) {h : ℝ} (hh : h < 0)
    (hden : approxPeriod a bᵢ h ≠ 0) :
    approxPeriod a bᵢ h * innerAvgUh1 a bᵢ dᵢ h = -dᵢ := by
  have hden' : -a * Real.log (-h) + bᵢ ≠ 0 := by rwa [approxPeriod_of_neg a bᵢ hh] at hden
  rw [approxPeriod_of_neg a bᵢ hh, innerAvgUh1_def, abs_of_neg hh]
  exact mul_div_cancel₀ _ hden'

/-- Asymptotic outer ($G_3$) Step (c) contribution to $z_N - \hat z_N$. -/
noncomputable def outerStepC (ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) (hN : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-(ε / Θ₃)) • ((a / 2 * (Θ₂ - Θ₁) * Real.log hN + (Θ₁ * b₂ - Θ₂ * b₁) / 2 + d₃) • fzC) +
    (ε * ((Θ₂ / Θ₃ - Θ₁ / Θ₃) / 4)) • A₃

/-- Definitional equality for `outerStepC`. -/
lemma outerStepC_def (ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) :
    outerStepC ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ = fun hN ↦
      (-(ε / Θ₃)) • ((a / 2 * (Θ₂ - Θ₁) * Real.log hN + (Θ₁ * b₂ - Θ₂ * b₁) / 2 + d₃) • fzC) +
        (ε * ((Θ₂ / Θ₃ - Θ₁ / Θ₃) / 4)) • A₃ := rfl

/-- Pointwise evaluation of `outerStepC`. -/
@[simp, grind =]
lemma outerStepC_apply (ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) (hN : ℝ) :
    outerStepC ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hN =
      (-(ε / Θ₃)) • ((a / 2 * (Θ₂ - Θ₁) * Real.log hN + (Θ₁ * b₂ - Θ₂ * b₁) / 2 + d₃) • fzC) +
        (ε * ((Θ₂ / Θ₃ - Θ₁ / Θ₃) / 4)) • A₃ := rfl

/-- Asymptotic inner ($G_i$) Step (c) contribution $-\varepsilon (d_i / \Theta_i) f_{z,C}$. -/
noncomputable def innerStepC (ε Θᵢ dᵢ : ℝ) (fzC : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (-(ε / Θᵢ) * dᵢ) • fzC

/-- Definitional equality for `innerStepC`. -/
lemma innerStepC_def (ε Θᵢ dᵢ : ℝ) (fzC : EuclideanSpace ℝ (Fin d)) :
    innerStepC ε Θᵢ dᵢ fzC = (-(ε / Θᵢ) * dᵢ) • fzC := rfl

/-- Exact discrepancy between the unsimplified outer Step (c) term and `outerStepC`. -/
lemma outerStepC_exact_sub (ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) {hN : ℝ} (hhN : 0 < hN) (hΘ₃ : Θ₃ ≠ 0)
    (hden : approxPeriod (2 * a) b₃ hN ≠ 0) :
    (ε / Θ₃) • (outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN •
        (approxPeriod (2 * a) b₃ hN • fzC + A₃)) -
      outerStepC ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hN =
      (-(ε / Θ₃ * ((Θ₂ - Θ₁) * b₃ / 4 + (Θ₁ * b₂ - Θ₂ * b₁) / 2 + d₃) /
        (-2 * a * Real.log hN + b₃))) • A₃ := by
  have hden' : -2 * a * Real.log hN + b₃ ≠ 0 := by
    simpa [approxPeriod_of_pos (2 * a) b₃ hhN, mul_assoc] using hden
  have hcancel := approxPeriod_mul_outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hhN hden
  have hlim := outerAvgUh1_eq_limit_sub a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN hden'
  ext k
  simp only [outerStepC_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hmul : (ε / Θ₃) * (outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN *
      (approxPeriod (2 * a) b₃ hN * fzC.ofLp k + A₃.ofLp k)) =
      (ε / Θ₃) * (approxPeriod (2 * a) b₃ hN * outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN) *
        fzC.ofLp k + (ε / Θ₃) * outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN * A₃.ofLp k := by ring
  rw [hmul, hcancel, hlim]; field_simp [hΘ₃, hden']; ring

/-- Quantitative $O(1 / |-2a\ln h_N + b_3|)$ bound for the outer Step (c) remainder. -/
theorem norm_outerStepC_sub_le (ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) {hN : ℝ} (hhN : 0 < hN) (hΘ₃ : Θ₃ ≠ 0)
    (hden : approxPeriod (2 * a) b₃ hN ≠ 0) :
    ‖(ε / Θ₃) • (outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN •
        (approxPeriod (2 * a) b₃ hN • fzC + A₃)) -
      outerStepC ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hN‖ ≤
      |ε / Θ₃| * |((Θ₂ - Θ₁) * b₃ / 4 + (Θ₁ * b₂ - Θ₂ * b₁) / 2 + d₃)| /
        |-2 * a * Real.log hN + b₃| * ‖A₃‖ := by
  rw [outerStepC_exact_sub ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hhN hΘ₃ hden, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_div, abs_mul]

private lemma linear_log_ne_zero_of_lt {c b y : ℝ} (hc : c ≠ 0) (hy : y < -(|b| + 1) / |c|) :
    -c * y + b ≠ 0 := by
  intro heq
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have h1 := (lt_div_iff₀ (neg_pos.mpr hc_neg)).mp (abs_of_neg hc_neg ▸ hy)
    linarith [le_abs_self b]
  · have h1 := (lt_div_iff₀ hc_pos).mp (abs_of_pos hc_pos ▸ hy)
    linarith [neg_abs_le b]

/-- Limit of the outer Step (c) remainder as $h_N \to 0^+$. -/
theorem tendsto_outerStepC_sub_nhdsGT (ε : ℝ) {a : ℝ} (ha : a ≠ 0) (b₁ b₂ b₃ Θ₁ Θ₂ : ℝ)
    {Θ₃ : ℝ} (hΘ₃ : Θ₃ ≠ 0) (d₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun hN : ℝ ↦
      (ε / Θ₃) • (outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN •
        (approxPeriod (2 * a) b₃ hN • fzC + A₃)) -
      outerStepC ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hN) (𝓝[>] 0) (𝓝 0) := by
  have huh1 := tendsto_outerAvgUh1_nhdsGT ha b₁ b₂ b₃ Θ₁ Θ₂ d₃
  have hA3 : Tendsto (fun hN : ℝ ↦
      ((ε / Θ₃) * (outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN - (Θ₂ - Θ₁) / 4)) • A₃)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun hN : ℝ ↦
        (ε / Θ₃) * (outerAvgUh1 a b₁ b₂ b₃ Θ₁ Θ₂ d₃ hN - (Θ₂ - Θ₁) / 4)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (huh1.sub (tendsto_const_nhds (x := (Θ₂ - Θ₁) / 4))).const_mul (ε / Θ₃)
    simpa using h0.smul_const A₃
  have hden_ev : ∀ᶠ hN in 𝓝[>] (0 : ℝ), approxPeriod (2 * a) b₃ hN ≠ 0 := by
    have hinv_top : ∀ᶠ hN in 𝓝[>] (0 : ℝ), Real.log hN < -(|b₃| + 1) / |2 * a| :=
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
    filter_upwards [self_mem_nhdsWithin, hinv_top] with h hh hlog
    rw [approxPeriod_of_pos (2 * a) b₃ hh]
    convert linear_log_ne_zero_of_lt (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha) hlog using 1
  refine hA3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_ev] with h hh hden
  have hden' : -2 * a * Real.log h + b₃ ≠ 0 := by
    simpa [approxPeriod_of_pos (2 * a) b₃ hh, mul_assoc] using hden
  rw [outerStepC_exact_sub ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hh hΘ₃ hden]
  congr 1; rw [outerAvgUh1_eq_limit_sub a b₁ b₂ b₃ Θ₁ Θ₂ d₃ h hden']; ring

/-- Exact discrepancy for the inner ($G_i$) Step (c) remainder for $h_N < 0$. -/
lemma innerStepC_exact_sub (ε a bᵢ Θᵢ dᵢ : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) {hN : ℝ} (hhN : hN < 0)
    (hden : approxPeriod a bᵢ hN ≠ 0) :
    (ε / Θᵢ) • (innerAvgUh1 a bᵢ dᵢ hN •
        (approxPeriod a bᵢ hN • fzC + Aᵢ)) - innerStepC ε Θᵢ dᵢ fzC =
      (ε / Θᵢ * innerAvgUh1 a bᵢ dᵢ hN) • Aᵢ := by
  have hcancel := approxPeriod_mul_innerAvgUh1 a bᵢ dᵢ hhN hden
  ext k
  simp only [innerStepC_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hmul : (ε / Θᵢ) * (innerAvgUh1 a bᵢ dᵢ hN *
      (approxPeriod a bᵢ hN * fzC.ofLp k + Aᵢ.ofLp k)) =
      (ε / Θᵢ) * (approxPeriod a bᵢ hN * innerAvgUh1 a bᵢ dᵢ hN) * fzC.ofLp k +
        (ε / Θᵢ * innerAvgUh1 a bᵢ dᵢ hN) * Aᵢ.ofLp k := by ring
  rw [hmul, hcancel]; ring

/-- Quantitative $O(1 / |-a\ln|h_N| + b_i|)$ bound for the inner ($G_i$) Step (c) remainder. -/
theorem norm_innerStepC_sub_le (ε a bᵢ Θᵢ dᵢ : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) {hN : ℝ} (hhN : hN < 0)
    (hden : approxPeriod a bᵢ hN ≠ 0) :
    ‖(ε / Θᵢ) • (innerAvgUh1 a bᵢ dᵢ hN •
        (approxPeriod a bᵢ hN • fzC + Aᵢ)) - innerStepC ε Θᵢ dᵢ fzC‖ ≤
      |ε / Θᵢ| * |dᵢ| / |-a * Real.log |hN| + bᵢ| * ‖Aᵢ‖ := by
  rw [innerStepC_exact_sub ε a bᵢ Θᵢ dᵢ fzC Aᵢ hhN hden, norm_smul, Real.norm_eq_abs,
    innerAvgUh1_def, abs_mul, abs_div _ (-a * Real.log |hN| + bᵢ), abs_neg]
  exact le_of_eq (by ring)

/-- Limit of the inner Step (c) remainder as $h_N \to 0^-$. -/
theorem tendsto_innerStepC_sub_nhdsLT (ε : ℝ) {a : ℝ} (ha : a ≠ 0) (bᵢ Θᵢ dᵢ : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun hN : ℝ ↦
      (ε / Θᵢ) • (innerAvgUh1 a bᵢ dᵢ hN •
        (approxPeriod a bᵢ hN • fzC + Aᵢ)) - innerStepC ε Θᵢ dᵢ fzC) (𝓝[<] 0) (𝓝 0) := by
  have huh1 := tendsto_innerAvgUh1_nhdsLT ha bᵢ dᵢ
  have hA : Tendsto (fun hN : ℝ ↦ (ε / Θᵢ * innerAvgUh1 a bᵢ dᵢ hN) • Aᵢ) (𝓝[<] 0) (𝓝 0) := by
    simpa using (by simpa using huh1.const_mul (ε / Θᵢ) :
      Tendsto (fun hN : ℝ ↦ ε / Θᵢ * innerAvgUh1 a bᵢ dᵢ hN) (𝓝[<] 0) (𝓝 0)).smul_const Aᵢ
  have hden_ev : ∀ᶠ hN in 𝓝[<] (0 : ℝ), approxPeriod a bᵢ hN ≠ 0 := by
    have hlog_abs : Tendsto (fun h : ℝ ↦ Real.log |h|) (𝓝[<] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_abs_nhdsNE_zero.mono_left
        (nhdsWithin_mono _ fun _ hh ↦ ne_of_lt hh))
    filter_upwards [hlog_abs.eventually (eventually_lt_atBot (-(|bᵢ| + 1) / |a|))] with h hlog
    rw [approxPeriod_def]; exact linear_log_ne_zero_of_lt ha hlog
  refine hA.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_ev] with h hh hden
  exact (innerStepC_exact_sub ε a bᵢ Θᵢ dᵢ fzC Aᵢ hh hden).symm

/-- Quantitative $O(1 / |-2a\ln h_N + b_3|)$ bound for outer ($G_3$) Step (d). -/
theorem norm_outerStepD_sub_le (ε a b₁ b₂ b₃ : ℝ) (A₁ A₂ g₃ : EuclideanSpace ℝ (Fin d))
    {hN : ℝ} (hden : -2 * a * Real.log hN + b₃ ≠ 0) :
    ‖ε • outerAvgUz1 a b₁ b₂ b₃ A₁ A₂ g₃ hN - (ε / 4) • (A₁ - A₂)‖ ≤
      |ε| / |-2 * a * Real.log hN + b₃| *
        ‖(b₃ / 4) • (A₁ - A₂) - (1 / 2 : ℝ) • (b₂ • A₁ - b₁ • A₂) + g₃‖ := by
  rw [outerAvgUz1_eq_limit_sub a b₁ b₂ b₃ A₁ A₂ g₃ hN hden]
  set R : EuclideanSpace ℝ (Fin d) :=
    (b₃ / 4) • (A₁ - A₂) - (1 / 2 : ℝ) • (b₂ • A₁ - b₁ • A₂) + g₃
  have hdiff : ε • ((1 / 4 : ℝ) • (A₁ - A₂) - (1 / (-2 * a * Real.log hN + b₃)) • R) -
      (ε / 4) • (A₁ - A₂) = -(ε / (-2 * a * Real.log hN + b₃)) • R := by
    ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_div]

/-- Limit of outer ($G_3$) Step (d) $\varepsilon u_{z,1}(h_N) \to (\varepsilon / 4)(A_1 - A_2)$ as
$h_N \to 0^+$. -/
theorem tendsto_outerStepD_nhdsGT (ε : ℝ) {a : ℝ} (ha : a ≠ 0) (b₁ b₂ b₃ : ℝ)
    (A₁ A₂ g₃ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun hN : ℝ ↦ ε • outerAvgUz1 a b₁ b₂ b₃ A₁ A₂ g₃ hN)
      (𝓝[>] 0) (𝓝 ((ε / 4) • (A₁ - A₂))) := by
  simpa [smul_smul, div_eq_mul_inv] using
    (tendsto_outerAvgUz1_nhdsGT ha b₁ b₂ b₃ A₁ A₂ g₃).const_smul ε

/-- Quantitative $O(1 / |-a\ln|h_N| + b_i|)$ bound for inner ($G_i$) Step (d). -/
theorem norm_innerStepD_le (ε a bᵢ : ℝ) (gᵢ : EuclideanSpace ℝ (Fin d)) {hN : ℝ}
    (hhN : hN < 0) (hden : -a * Real.log |hN| + bᵢ ≠ 0) :
    ‖ε • innerAvgUz1 a bᵢ gᵢ hN‖ = |ε| / |-a * Real.log |hN| + bᵢ| * ‖gᵢ‖ := by
  have hden' : -a * Real.log (-hN) + bᵢ ≠ 0 := by rwa [abs_of_neg hhN] at hden
  rw [innerAvgUz1_def, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_neg hhN]
  congr 1
  rw [eq_div_iff (abs_ne_zero.mpr hden'), abs_mul, abs_div, abs_neg, abs_one, mul_one_div,
    div_mul_cancel₀ _ (abs_ne_zero.mpr hden')]

/-- Limit of inner ($G_i$) Step (d) $\varepsilon u_{z,1}(h_N) \to 0$ as $h_N \to 0^-$. -/
theorem tendsto_innerStepD_nhdsLT (ε : ℝ) {a : ℝ} (ha : a ≠ 0) (bᵢ : ℝ)
    (gᵢ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun hN : ℝ ↦ ε • innerAvgUz1 a bᵢ gᵢ hN) (𝓝[<] 0) (𝓝 0) := by
  simpa using (tendsto_innerAvgUz1_nhdsLT ha bᵢ gᵢ).const_smul ε

private lemma abs_log_sub_log_le_of_pos {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha_pos : 0 < a := lt_of_lt_of_le hm ha
  have hb_pos : 0 < b := lt_of_lt_of_le hm hb
  have h1 : Real.log a - Real.log b ≤ |a - b| / m := by
    rw [← Real.log_div ha_pos.ne' hb_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    have hgap : a / b - 1 = (a - b) / b := by field_simp [hb_pos.ne']
    have hdiv : (a - b) / b ≤ |a - b| / m := div_le_div₀ (abs_nonneg _) (le_abs_self _) hm hb
    linarith
  have h2 : Real.log b - Real.log a ≤ |a - b| / m := by
    rw [← Real.log_div hb_pos.ne' ha_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hgap : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
    have hdiv : (b - a) / a ≤ |a - b| / m := by
      rw [abs_sub_comm]
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hm ha
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma norm_linearization_rem_le {R : ℝ → EuclideanSpace ℝ (Fin d)} {c y₀ y₁ δ : ℝ}
    {fzC : EuclideanSpace ℝ (Fin d)} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hgap : y₁ - y₀ = δ)
    (hderiv : ∀ y ∈ Icc (min y₀ y₁) (max y₀ y₁),
      HasDerivAt R ((c * (Real.log y - Real.log y₀)) • fzC) y) :
    ‖R y₁ - R y₀‖ ≤ |c| * (δ ^ 2 / min y₀ y₁) * ‖fzC‖ := by
  set m : ℝ := min y₀ y₁
  have hm : 0 < m := lt_min hy₀ hy₁
  have hbound : ∀ y ∈ Icc m (max y₀ y₁),
      ‖((c * (Real.log y - Real.log y₀)) • fzC)‖ ≤ |c| * (|δ| / m) * ‖fzC‖ := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hlog_le := abs_log_sub_log_le_of_pos hm hy.1 (min_le_left _ _)
    have hy_gap : |y - y₀| ≤ |δ| := by
      have hlo : m ≤ y := hy.1; have hhi : y ≤ max y₀ y₁ := hy.2; dsimp only [m] at hlo
      rcases le_total y₀ y₁ with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hgap])]; linarith
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hgap])]; linarith
    have hlog_final : |Real.log y - Real.log y₀| ≤ |δ| / m :=
      hlog_le.trans (div_le_div_of_nonneg_right hy_gap hm.le)
    gcongr
  have hmvt := (convex_Icc m (max y₀ y₁)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy ↦ (hderiv y hy).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy ↦ by simpa using hbound y hy)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, hgap] at hmvt
  refine hmvt.trans_eq ?_
  rw [← sq_abs δ]; ring

/-- **Genuine `HasDerivAt` linearization for outer ($G_3$) Step (c)**:
given any $C^1$ averaged trajectory `w : ℝ → ℝ × EuclideanSpace ℝ (Fin d)` satisfying
`HasDerivAt w (outerAvgField ε a b₃ Θ₃ fzC A₃ (w t)) t` on `uIcc tN tHat` with
$(w(\hat t_N))_1 = h_N$, $(w(t_N))_1 = h_N - \varepsilon u_{h,1}$, $\Theta_3 \neq 0$,
$(w(t))_1 > 0$, and $T((w(t))_1) \neq 0$ on `uIcc tN tHat`, the slow displacement
$(w(t_N))_2 - (w(\hat t_N))_2$ matches $(\varepsilon / \Theta_3) u_{h,1} (T(h_N) f_{z,C} + A_3)$
up to $(2|a|/|\Theta_3|) \cdot ((\varepsilon u_{h,1})^2 / \min(h_N, h_N - \varepsilon u_{h,1}))
\|f_{z,C}\|$. -/
theorem outerAvgZ_linearization {ε a b₃ Θ₃ hN uh1 tN tHat : ℝ}
    {fzC A₃ : EuclideanSpace ℝ (Fin d)}
    {w : ℝ → ℝ × EuclideanSpace ℝ (Fin d)} (hΘ₃ : Θ₃ ≠ 0)
    (hw : ∀ t ∈ uIcc tN tHat, HasDerivAt w (outerAvgField ε a b₃ Θ₃ fzC A₃ (w t)) t)
    (hh : ∀ t ∈ uIcc tN tHat, 0 < (w t).1)
    (hT : ∀ t ∈ uIcc tN tHat, approxPeriod (2 * a) b₃ (w t).1 ≠ 0)
    (htHat : (w tHat).1 = hN) (htN : (w tN).1 = hN - ε * uh1) :
    ‖((w tN).2 - (w tHat).2) -
        (ε / Θ₃) • (uh1 • (approxPeriod (2 * a) b₃ hN • fzC + A₃))‖ ≤
      (2 * |a| / |Θ₃|) * ((ε * uh1) ^ 2 / min hN (hN - ε * uh1)) * ‖fzC‖ := by
  have hdisp : (w tN).2 - (w tHat).2 =
      outerStepA a b₃ Θ₃ fzC A₃ (hN - ε * uh1) - outerStepA a b₃ Θ₃ fzC A₃ hN := by
    rcases le_total tHat tN with hle | hle
    · have huIcc : Icc tHat tN = uIcc tN tHat := by rw [uIcc_comm, uIcc_of_le hle]
      have heq := outerAvgField_integral_eq hle hΘ₃
        (fun t ht ↦ (hw t (huIcc ▸ ht)).hasDerivWithinAt)
        (fun t ht ↦ hh t (huIcc ▸ ht)) (fun t ht ↦ hT t (huIcc ▸ ht))
      rwa [htHat, htN] at heq
    · have huIcc : Icc tN tHat = uIcc tN tHat := (uIcc_of_le hle).symm
      have heq := outerAvgField_integral_eq hle hΘ₃
        (fun t ht ↦ (hw t (huIcc ▸ ht)).hasDerivWithinAt)
        (fun t ht ↦ hh t (huIcc ▸ ht)) (fun t ht ↦ hT t (huIcc ▸ ht))
      rw [htHat, htN] at heq
      rw [← neg_sub (w tHat).2 (w tN).2, heq, neg_sub]
  have hhN : 0 < hN := htHat ▸ hh tHat right_mem_uIcc
  have hhN' : 0 < hN - ε * uh1 := htN ▸ hh tN left_mem_uIcc
  let v₀ : EuclideanSpace ℝ (Fin d) := (-(1 / Θ₃)) • (approxPeriod (2 * a) b₃ hN • fzC + A₃)
  let R : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ outerStepA a b₃ Θ₃ fzC A₃ h - h • v₀
  have hR_eq : ((w tN).2 - (w tHat).2) -
      (ε / Θ₃) • (uh1 • (approxPeriod (2 * a) b₃ hN • fzC + A₃)) =
      R (hN - ε * uh1) - R hN := by
    rw [hdisp]
    ext k
    simp only [R, v₀, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hΘ₃]
    ring
  rw [hR_eq]
  have hderiv : ∀ h ∈ Icc (min hN (hN - ε * uh1)) (max hN (hN - ε * uh1)),
      HasDerivAt R ((2 * a / Θ₃ * (Real.log h - Real.log hN)) • fzC) h := by
    intro h hmem
    have hh_pos : 0 < h := lt_of_lt_of_le (lt_min hhN hhN') hmem.1
    refine ((hasDerivAt_outerStepA a b₃ Θ₃ fzC A₃ hh_pos).sub
      ((hasDerivAt_id h).smul_const v₀)).congr_deriv ?_
    ext k
    simp only [v₀, approxPeriod_of_pos (2 * a) b₃ hh_pos,
      approxPeriod_of_pos (2 * a) b₃ hhN, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, one_mul]
    field_simp [hΘ₃]
    ring
  have hbound := norm_linearization_rem_le hhN hhN' (by ring : (hN - ε * uh1) - hN = -(ε * uh1))
    hderiv
  refine hbound.trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), neg_sq]

/-- **Genuine `HasDerivAt` linearization for inner ($G_i$) Step (c)**:
analogous to `outerAvgZ_linearization` for negative energies $h_N < 0$ along `innerAvgField`. -/
theorem innerAvgZ_linearization {ε a bᵢ Θᵢ hN uh1 tN tHat : ℝ}
    {fzC Aᵢ : EuclideanSpace ℝ (Fin d)}
    {w : ℝ → ℝ × EuclideanSpace ℝ (Fin d)} (hΘᵢ : Θᵢ ≠ 0)
    (hw : ∀ t ∈ uIcc tN tHat, HasDerivAt w (innerAvgField ε a bᵢ Θᵢ fzC Aᵢ (w t)) t)
    (hh : ∀ t ∈ uIcc tN tHat, (w t).1 < 0)
    (hT : ∀ t ∈ uIcc tN tHat, approxPeriod a bᵢ (w t).1 ≠ 0)
    (htHat : (w tHat).1 = hN) (htN : (w tN).1 = hN - ε * uh1) :
    ‖((w tN).2 - (w tHat).2) -
        (ε / Θᵢ) • (uh1 • (approxPeriod a bᵢ hN • fzC + Aᵢ))‖ ≤
      (|a| / |Θᵢ|) * ((ε * uh1) ^ 2 / min (-hN) (-(hN - ε * uh1))) * ‖fzC‖ := by
  have hdisp : (w tN).2 - (w tHat).2 =
      innerStepA a bᵢ Θᵢ fzC Aᵢ (hN - ε * uh1) - innerStepA a bᵢ Θᵢ fzC Aᵢ hN := by
    rcases le_total tHat tN with hle | hle
    · have huIcc : Icc tHat tN = uIcc tN tHat := by rw [uIcc_comm, uIcc_of_le hle]
      have heq := innerAvgField_integral_eq hle hΘᵢ
        (fun t ht ↦ (hw t (huIcc ▸ ht)).hasDerivWithinAt)
        (fun t ht ↦ hh t (huIcc ▸ ht)) (fun t ht ↦ hT t (huIcc ▸ ht))
      rwa [htHat, htN] at heq
    · have huIcc : Icc tN tHat = uIcc tN tHat := (uIcc_of_le hle).symm
      have heq := innerAvgField_integral_eq hle hΘᵢ
        (fun t ht ↦ (hw t (huIcc ▸ ht)).hasDerivWithinAt)
        (fun t ht ↦ hh t (huIcc ▸ ht)) (fun t ht ↦ hT t (huIcc ▸ ht))
      rw [htHat, htN] at heq
      rw [← neg_sub (w tHat).2 (w tN).2, heq, neg_sub]
  have hhN : 0 < -hN := neg_pos.mpr (htHat ▸ hh tHat right_mem_uIcc)
  have hhN' : 0 < -(hN - ε * uh1) := neg_pos.mpr (htN ▸ hh tN left_mem_uIcc)
  let v₀ : EuclideanSpace ℝ (Fin d) := (1 / Θᵢ) • (approxPeriod a bᵢ hN • fzC + Aᵢ)
  let R : ℝ → EuclideanSpace ℝ (Fin d) := fun y ↦ innerStepA a bᵢ Θᵢ fzC Aᵢ (-y) - y • v₀
  have hR_eq : ((w tN).2 - (w tHat).2) -
      (ε / Θᵢ) • (uh1 • (approxPeriod a bᵢ hN • fzC + Aᵢ)) =
      R (-(hN - ε * uh1)) - R (-hN) := by
    rw [hdisp]
    ext k
    simp only [R, v₀, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hΘᵢ]
    ring
  rw [hR_eq]
  have hderiv : ∀ y ∈ Icc (min (-hN) (-(hN - ε * uh1))) (max (-hN) (-(hN - ε * uh1))),
      HasDerivAt R ((-a / Θᵢ * (Real.log y - Real.log (-hN))) • fzC) y := by
    intro y hymem
    have hy_pos : 0 < y := lt_of_lt_of_le (lt_min hhN hhN') hymem.1
    have hcomp : HasDerivAt (fun x : ℝ ↦ innerStepA a bᵢ Θᵢ fzC Aᵢ (-x))
        ((-1 : ℝ) • (-(1 / Θᵢ)) • (approxPeriod a bᵢ (-y) • fzC + Aᵢ)) y :=
      (hasDerivAt_innerStepA a bᵢ Θᵢ fzC Aᵢ (neg_ne_zero.mpr hy_pos.ne')).scomp y
        (hasDerivAt_neg y)
    refine (hcomp.sub ((hasDerivAt_id y).smul_const v₀)).congr_deriv ?_
    ext k
    simp only [v₀, approxPeriod_def, abs_neg, abs_of_pos hy_pos, abs_of_neg (neg_pos.mp hhN),
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, one_mul]
    field_simp [hΘᵢ]
    ring
  have hbound := norm_linearization_rem_le hhN hhN'
    (by ring : -(hN - ε * uh1) - -hN = ε * uh1) hderiv
  refine hbound.trans_eq ?_
  rw [abs_div, abs_neg]

end PrincipalAveragedODE

/-! ### Step (b): round-by-round trapezoidal remainders -/

section TrapezoidalStepB

variable {d : ℕ}

/-- Outer ($G_3$) energy grid $h_n = h_0 + n \varepsilon \Theta_3$ along the $N$ rounds from
$t_0$ backwards to $t_N$. -/
def outerHGrid (h₀ ε Θ₃ : ℝ) (n : ℕ) : ℝ :=
  h₀ + n * (ε * Θ₃)

/-- Definitional equality for `outerHGrid`. -/
lemma outerHGrid_def (h₀ ε Θ₃ : ℝ) :
    outerHGrid h₀ ε Θ₃ = fun n : ℕ ↦ h₀ + n * (ε * Θ₃) := rfl

/-- Pointwise evaluation of `outerHGrid`. -/
@[simp, grind =]
lemma outerHGrid_apply (h₀ ε Θ₃ : ℝ) (n : ℕ) :
    outerHGrid h₀ ε Θ₃ n = h₀ + n * (ε * Θ₃) := rfl

/-- Single-round discrete slow-variable increment $z_{n+1} - z_n$ in $G_3$. -/
noncomputable def outerDiscreteDeltaZ (ε a b₃ Θ₁ Θ₃ : ℝ)
    (fzC A₃ : EuclideanSpace ℝ (Fin d)) (h₀ : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (-ε * (-(a / 2) * Real.log (outerHGrid h₀ ε Θ₃ n) - a * Real.log (outerHGrid h₀ ε Θ₃ n + ε * Θ₁) -
    (a / 2) * Real.log (outerHGrid h₀ ε Θ₃ (n + 1)) + b₃)) • fzC - ε • A₃

/-- Definitional equality for `outerDiscreteDeltaZ`. -/
lemma outerDiscreteDeltaZ_def (ε a b₃ Θ₁ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) (h₀ : ℝ) :
    outerDiscreteDeltaZ ε a b₃ Θ₁ Θ₃ fzC A₃ h₀ = fun n ↦
      (-ε * (-(a / 2) * Real.log (outerHGrid h₀ ε Θ₃ n) -
        a * Real.log (outerHGrid h₀ ε Θ₃ n + ε * Θ₁) -
        (a / 2) * Real.log (outerHGrid h₀ ε Θ₃ (n + 1)) + b₃)) • fzC - ε • A₃ := rfl

/-- Pointwise evaluation of `outerDiscreteDeltaZ`. -/
@[simp, grind =]
lemma outerDiscreteDeltaZ_apply (ε a b₃ Θ₁ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    (h₀ : ℝ) (n : ℕ) :
    outerDiscreteDeltaZ ε a b₃ Θ₁ Θ₃ fzC A₃ h₀ n =
      (-ε * (-(a / 2) * Real.log (outerHGrid h₀ ε Θ₃ n) -
        a * Real.log (outerHGrid h₀ ε Θ₃ n + ε * Θ₁) -
        (a / 2) * Real.log (outerHGrid h₀ ε Θ₃ (n + 1)) + b₃)) • fzC - ε • A₃ := rfl

/-- Single-round averaged slow-variable increment $\hat z|_{h=h_{n+1}} - \hat z|_{h=h_n}$ in
$G_3$. -/
noncomputable def outerAvgDeltaZ (ε a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    (h₀ : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (-(1 / Θ₃) * ∫ h in (outerHGrid h₀ ε Θ₃ n)..(outerHGrid h₀ ε Θ₃ (n + 1)),
    (-2 * a * Real.log h + b₃)) • fzC - ε • A₃

/-- Definitional equality for `outerAvgDeltaZ`. -/
lemma outerAvgDeltaZ_def (ε a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d)) (h₀ : ℝ) :
    outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ = fun n ↦
      (-(1 / Θ₃) * ∫ h in (outerHGrid h₀ ε Θ₃ n)..(outerHGrid h₀ ε Θ₃ (n + 1)),
        (-2 * a * Real.log h + b₃)) • fzC - ε • A₃ := rfl

/-- Pointwise evaluation of `outerAvgDeltaZ`. -/
@[simp, grind =]
lemma outerAvgDeltaZ_apply (ε a b₃ Θ₃ : ℝ) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    (h₀ : ℝ) (n : ℕ) :
    outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n =
      (-(1 / Θ₃) * ∫ h in (outerHGrid h₀ ε Θ₃ n)..(outerHGrid h₀ ε Θ₃ (n + 1)),
        (-2 * a * Real.log h + b₃)) • fzC - ε • A₃ := rfl

/-- Exact reduction of the outer ($G_3$) Step (b) round-by-round discrepancy
$\sum_{n=0}^{N-1} (\Delta\hat z_n - \Delta z_n)$ to `doubleLoopTrapSum`. -/
theorem sum_outerAvgDeltaZ_sub_discrete_eq {ε a b₃ Θ₁ Θ₃ h₀ : ℝ} (hε : 0 < ε) (hΘ₁ : 0 < Θ₁)
    (hΘ₃ : 0 < Θ₃) (hh₀ : 0 < h₀) (fzC A₃ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
          outerDiscreteDeltaZ ε a b₃ Θ₁ Θ₃ fzC A₃ h₀ n) =
      (ε * a * doubleLoopTrapSum (h₀ / (ε * Θ₃)) (Θ₁ / Θ₃) (ε * Θ₃) N) • fzC := by
  have hξ : 0 < h₀ / (ε * Θ₃) := div_pos hh₀ (mul_pos hε hΘ₃)
  have hterm : ∀ n ∈ Finset.range N,
      outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
        outerDiscreteDeltaZ ε a b₃ Θ₁ Θ₃ fzC A₃ h₀ n =
      (ε * a * ((2 / (ε * Θ₃)) *
          (∫ u in ((ε * Θ₃) * (h₀ / (ε * Θ₃) + n))..((ε * Θ₃) * (h₀ / (ε * Θ₃) + (n + 1 : ℕ))),
            Real.log u) -
          (Real.log ((ε * Θ₃) * (h₀ / (ε * Θ₃) + n)) / 2 +
            Real.log ((ε * Θ₃) * (h₀ / (ε * Θ₃) + n) + ε * Θ₁) +
            Real.log ((ε * Θ₃) * (h₀ / (ε * Θ₃) + (n + 1 : ℕ))) / 2))) • fzC := by
    intro n _
    have hgrid : ∀ m : ℕ, outerHGrid h₀ ε Θ₃ m = (ε * Θ₃) * (h₀ / (ε * Θ₃) + m) := by
      intro m; simp only [outerHGrid_apply]; field_simp [hε.ne', hΘ₃.ne']
    have hint :
        (∫ h in (outerHGrid h₀ ε Θ₃ n)..(outerHGrid h₀ ε Θ₃ (n + 1)), (-2 * a * Real.log h + b₃)) =
          (-2 * a) * (∫ h in (outerHGrid h₀ ε Θ₃ n)..(outerHGrid h₀ ε Θ₃ (n + 1)), Real.log h) +
            b₃ * (ε * Θ₃) := by
      have heq : (fun h ↦ -2 * a * Real.log h + b₃) = (fun h ↦ (-2 * a) * Real.log h + b₃) :=
        funext fun h ↦ by ring
      rw [heq, intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_log'.const_mul (-2 * a)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        show outerHGrid h₀ ε Θ₃ (n + 1) - outerHGrid h₀ ε Θ₃ n = ε * Θ₃ by
          simp only [outerHGrid_apply, Nat.cast_succ]; ring,
        smul_eq_mul, mul_comm (ε * Θ₃) b₃]
    rw [outerAvgDeltaZ_apply, outerDiscreteDeltaZ_apply, hint, sub_sub_sub_cancel_right, ← sub_smul,
      hgrid n, hgrid (n + 1)]
    congr 1; field_simp [hε.ne', hΘ₃.ne']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.mul_sum,
    doubleLoopTrapSum_scaled hξ hε hΘ₁ hΘ₃ N]

private lemma outerStepB_sum_sub_eq {ε a b₃ Θ₁ Θ₂ Θ₃ h₀ : ℝ} (hε : 0 < ε) (hΘ₁ : 0 < Θ₁)
    (hΘ₂ : 0 < Θ₂) (hΘ₃ : Θ₃ = Θ₁ + Θ₂) (hh₀ : 0 < h₀) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    (N : ℕ) :
    let ξ₃ := h₀ / (ε * Θ₃); let θ₁ := Θ₁ / Θ₃; let θ₂ := Θ₂ / Θ₃
    (∑ n ∈ Finset.range N, (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
        outerDiscreteDeltaZ ε a b₃ Θ₁ Θ₃ fzC A₃ h₀ n)) -
      (ε * a * (1 / 2 * (θ₂ - θ₁) * (Real.log (outerHGrid h₀ ε Θ₃ N) - Real.log h₀))) • fzC =
      (ε * a * (doubleLoopTrapSum ξ₃ θ₁ (ε * Θ₃) N -
        1 / 2 * (θ₂ - θ₁) *
          (Real.log ((ε * Θ₃) * (ξ₃ + N)) - Real.log ((ε * Θ₃) * ξ₃)))) • fzC := by
  intro ξ₃ θ₁ θ₂
  have hΘ₃_pos : 0 < Θ₃ := by linarith
  have hΔ : 0 < ε * Θ₃ := mul_pos hε hΘ₃_pos
  have hh0_eq : h₀ = (ε * Θ₃) * ξ₃ := by simp only [ξ₃]; field_simp [hΔ.ne']
  have hhN_eq : outerHGrid h₀ ε Θ₃ N = (ε * Θ₃) * (ξ₃ + N) := by
    simp only [outerHGrid_apply, ξ₃]; field_simp [hΔ.ne']
  rw [sum_outerAvgDeltaZ_sub_discrete_eq hε hΘ₁ hΘ₃_pos hh₀ fzC A₃ N, hhN_eq, ← hh0_eq, ← sub_smul]
  congr 1; ring

/-- Quantitative $O(1 / N)$ bound for the outer ($G_3$) Step (b) remainder. -/
theorem norm_outerStepB_sub_limit_le {ε a b₃ Θ₁ Θ₂ Θ₃ h₀ : ℝ} (hε : 0 < ε) (hΘ₁ : 0 < Θ₁)
    (hΘ₂ : 0 < Θ₂) (hΘ₃ : Θ₃ = Θ₁ + Θ₂) (hh₀ : 0 < h₀) (fzC A₃ : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hN : 1 ≤ N) :
    let ξ₃ := h₀ / (ε * Θ₃); let θ₁ := Θ₁ / Θ₃; let θ₂ := Θ₂ / Θ₃
    ‖(∑ n ∈ Finset.range N, (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
        outerDiscreteDeltaZ ε a b₃ Θ₁ Θ₃ fzC A₃ h₀ n)) -
      (ε * a * (1 / 2 * (θ₂ - θ₁) * (Real.log (outerHGrid h₀ ε Θ₃ N) - Real.log h₀))) • fzC -
      (ε * a * doubleLoopTrapLimit ξ₃ θ₁ θ₂) • fzC‖ ≤
      |ε * a| * ((1 / 6 + θ₁ * |θ₁ - 1 / 2| + θ₁ ^ 2 + θ₁ ^ 3) / N) * ‖fzC‖ := by
  intro ξ₃ θ₁ θ₂
  have hΘ₃_pos : 0 < Θ₃ := by linarith
  have hΔ : 0 < ε * Θ₃ := mul_pos hε hΘ₃_pos
  have hθsum : θ₁ + θ₂ = 1 := by simp only [θ₁, θ₂, ← add_div]; rw [← hΘ₃, div_self hΘ₃_pos.ne']
  rw [outerStepB_sum_sub_eq hε hΘ₁ hΘ₂ hΘ₃ hh₀ fzC A₃ N, ← sub_smul, ← mul_sub, norm_smul,
    Real.norm_eq_abs, abs_mul]
  have htrap := abs_doubleLoopTrapSum_sub_limit_le (div_pos hh₀ hΔ) (div_pos hΘ₁ hΘ₃_pos) hθsum
    hΔ hN
  gcongr

/-- Asymptotic $N \to \infty$ convergence of the outer ($G_3$) Step (b) remainder. -/
theorem tendsto_outerStepB {ε a b₃ Θ₁ Θ₂ Θ₃ h₀ : ℝ} (hε : 0 < ε) (hΘ₁ : 0 < Θ₁)
    (hΘ₂ : 0 < Θ₂) (hΘ₃ : Θ₃ = Θ₁ + Θ₂) (hh₀ : 0 < h₀) (fzC A₃ : EuclideanSpace ℝ (Fin d)) :
    let ξ₃ := h₀ / (ε * Θ₃); let θ₁ := Θ₁ / Θ₃; let θ₂ := Θ₂ / Θ₃
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
        outerDiscreteDeltaZ ε a b₃ Θ₁ Θ₃ fzC A₃ h₀ n)) -
      (ε * a * (1 / 2 * (θ₂ - θ₁) * (Real.log (outerHGrid h₀ ε Θ₃ N) - Real.log h₀))) • fzC)
      atTop (𝓝 ((ε * a * doubleLoopTrapLimit ξ₃ θ₁ θ₂) • fzC)) := by
  intro ξ₃ θ₁ θ₂
  have hΘ₃_pos : 0 < Θ₃ := by linarith
  have hΔ : 0 < ε * Θ₃ := mul_pos hε hΘ₃_pos
  have hθsum : θ₁ + θ₂ = 1 := by simp only [θ₁, θ₂, ← add_div]; rw [← hΘ₃, div_self hΘ₃_pos.ne']
  have hvec := ((tendsto_doubleLoopTrapSum (div_pos hh₀ hΔ) (div_pos hΘ₁ hΘ₃_pos)
    hθsum hΔ).const_mul (ε * a)).smul_const fzC
  exact hvec.congr fun N ↦ (outerStepB_sum_sub_eq hε hΘ₁ hΘ₂ hΘ₃ hh₀ fzC A₃ N).symm

/-- Inner ($G_i$, $i = 1, 2$) energy grid $h_n = h_0' - n \varepsilon \Theta_i$. -/
def innerHGrid (h₀' ε Θᵢ : ℝ) (n : ℕ) : ℝ := h₀' - n * (ε * Θᵢ)

/-- Definitional equality for `innerHGrid`. -/
lemma innerHGrid_def (h₀' ε Θᵢ : ℝ) : innerHGrid h₀' ε Θᵢ = fun n : ℕ ↦ h₀' - n * (ε * Θᵢ) := rfl

/-- Pointwise evaluation of `innerHGrid`. -/
@[simp, grind =]
lemma innerHGrid_apply (h₀' ε Θᵢ : ℝ) (n : ℕ) : innerHGrid h₀' ε Θᵢ n = h₀' - n * (ε * Θᵢ) := rfl

/-- Single-round discrete slow-variable increment $z_{n+1} - z_n$ in an inner domain $G_i$. -/
noncomputable def innerDiscreteDeltaZ (ε a bᵢ Θᵢ : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (h₀' : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (ε * (-(a / 2) * Real.log |innerHGrid h₀' ε Θᵢ n| -
    (a / 2) * Real.log |innerHGrid h₀' ε Θᵢ (n + 1)| + bᵢ)) • fzC + ε • Aᵢ

/-- Definitional equality for `innerDiscreteDeltaZ`. -/
lemma innerDiscreteDeltaZ_def (ε a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (h₀' : ℝ) :
    innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' = fun n ↦
      (ε * (-(a / 2) * Real.log |innerHGrid h₀' ε Θᵢ n| -
        (a / 2) * Real.log |innerHGrid h₀' ε Θᵢ (n + 1)| + bᵢ)) • fzC + ε • Aᵢ := rfl

/-- Pointwise evaluation of `innerDiscreteDeltaZ`. -/
@[simp, grind =]
lemma innerDiscreteDeltaZ_apply (ε a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (h₀' : ℝ) (n : ℕ) :
    innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n =
      (ε * (-(a / 2) * Real.log |innerHGrid h₀' ε Θᵢ n| -
        (a / 2) * Real.log |innerHGrid h₀' ε Θᵢ (n + 1)| + bᵢ)) • fzC + ε • Aᵢ := rfl

/-- Single-round averaged slow-variable increment $\hat z|_{h=h_{n+1}} - \hat z|_{h=h_n}$ in
an inner domain $G_i$. -/
noncomputable def innerAvgDeltaZ (ε a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (h₀' : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (-(1 / Θᵢ) * ∫ h in (innerHGrid h₀' ε Θᵢ n)..(innerHGrid h₀' ε Θᵢ (n + 1)),
    (-a * Real.log |h| + bᵢ)) • fzC + ε • Aᵢ

/-- Definitional equality for `innerAvgDeltaZ`. -/
lemma innerAvgDeltaZ_def (ε a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (h₀' : ℝ) :
    innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' = fun n ↦
      (-(1 / Θᵢ) * ∫ h in (innerHGrid h₀' ε Θᵢ n)..(innerHGrid h₀' ε Θᵢ (n + 1)),
        (-a * Real.log |h| + bᵢ)) • fzC + ε • Aᵢ := rfl

/-- Pointwise evaluation of `innerAvgDeltaZ`. -/
@[simp, grind =]
lemma innerAvgDeltaZ_apply (ε a bᵢ Θᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (h₀' : ℝ) (n : ℕ) :
    innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n =
      (-(1 / Θᵢ) * ∫ h in (innerHGrid h₀' ε Θᵢ n)..(innerHGrid h₀' ε Θᵢ (n + 1)),
        (-a * Real.log |h| + bᵢ)) • fzC + ε • Aᵢ := rfl

/-- Exact reduction of the inner ($G_i$) Step (b) round-by-round discrepancy to
`singleLoopTrapSum`. -/
theorem sum_innerAvgDeltaZ_sub_discrete_eq {ε a bᵢ Θᵢ h₀' : ℝ} (hε : 0 < ε) (hΘᵢ : 0 < Θᵢ)
    (hh₀' : h₀' < 0) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
          innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n) =
      (-ε * a * singleLoopTrapSum ((-h₀') / (ε * Θᵢ)) N) • fzC := by
  set Δ : ℝ := ε * Θᵢ
  set ξᵢ : ℝ := (-h₀') / Δ
  have hΔ : 0 < Δ := mul_pos hε hΘᵢ
  have hξᵢ : 0 < ξᵢ := div_pos (neg_pos.mpr hh₀') hΔ
  have hgrid : ∀ n : ℕ, innerHGrid h₀' ε Θᵢ n = -(Δ * (ξᵢ + n)) := by
    intro n; simp only [innerHGrid_apply, ξᵢ, Δ]; field_simp [hΔ.ne']; ring
  have hterm : ∀ n ∈ Finset.range N,
      innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
        innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n =
      (a / Θᵢ * (∫ h in (innerHGrid h₀' ε Θᵢ n)..(innerHGrid h₀' ε Θᵢ (n + 1)), Real.log h) +
        ε * a * (Real.log |innerHGrid h₀' ε Θᵢ n| / 2 +
          Real.log |innerHGrid h₀' ε Θᵢ (n + 1)| / 2)) • fzC := by
    intro n _
    have hint :
        (∫ h in (innerHGrid h₀' ε Θᵢ n)..(innerHGrid h₀' ε Θᵢ (n + 1)),
          (-a * Real.log |h| + bᵢ)) =
          (-a) * (∫ h in (innerHGrid h₀' ε Θᵢ n)..(innerHGrid h₀' ε Θᵢ (n + 1)), Real.log h) +
            bᵢ * (-Δ) := by
      have heq : (fun h ↦ -a * Real.log |h| + bᵢ) = (fun h ↦ (-a) * Real.log h + bᵢ) := by
        ext h; rw [Real.log_abs]
      rw [heq, intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_log'.const_mul (-a)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        show innerHGrid h₀' ε Θᵢ (n + 1) - innerHGrid h₀' ε Θᵢ n = -Δ by
          simp only [innerHGrid_apply, Δ, Nat.cast_succ]; ring,
        smul_eq_mul, mul_comm (-Δ) bᵢ]
    rw [innerAvgDeltaZ_apply, innerDiscreteDeltaZ_apply, hint, add_sub_add_right_eq_sub, ← sub_smul]
    congr 1; field_simp [hΘᵢ.ne']; rw [show Δ = ε * Θᵢ from rfl]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ ↦ intervalIntegral.intervalIntegrable_log'),
    integral_log, hgrid 0, hgrid N, Nat.cast_zero, add_zero]
  have hlog_neg_mul : ∀ t : ℝ, 0 < t → Real.log (-(Δ * t)) = Real.log Δ + Real.log t :=
    fun t ht ↦ by rw [Real.log_neg_eq_log, Real.log_mul hΔ.ne' ht.ne']
  have hlog_abs : ∀ n : ℕ, Real.log |innerHGrid h₀' ε Θᵢ n| = Real.log Δ + Real.log (ξᵢ + n) :=
    fun n ↦ by rw [hgrid n, abs_neg, abs_of_pos (mul_pos hΔ (by positivity)),
      Real.log_mul hΔ.ne' (by positivity)]
  have hdisc_sum :
      ∑ n ∈ Finset.range N,
          (Real.log |innerHGrid h₀' ε Θᵢ n| / 2 + Real.log |innerHGrid h₀' ε Θᵢ (n + 1)| / 2) =
        N * Real.log Δ +
          ∑ n ∈ Finset.range N, (Real.log (ξᵢ + n) / 2 + Real.log (ξᵢ + n + 1) / 2) := by
    have ht : ∀ n ∈ Finset.range N,
        Real.log |innerHGrid h₀' ε Θᵢ n| / 2 + Real.log |innerHGrid h₀' ε Θᵢ (n + 1)| / 2 =
          Real.log Δ + (Real.log (ξᵢ + n) / 2 + Real.log (ξᵢ + n + 1) / 2) := fun n _ ↦ by
      rw [hlog_abs n, hlog_abs (n + 1), Nat.cast_succ, ← add_assoc]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hdisc_sum, hlog_neg_mul (ξᵢ + N) (by positivity), hlog_neg_mul ξᵢ hξᵢ,
    singleLoopTrapSum_def, integral_log]
  congr 1; rw [show Δ = ε * Θᵢ from rfl]; field_simp [hΘᵢ.ne']; ring

/-- Quantitative $1 / (12 (\xi_i + N))$ norm bound for the inner ($G_i$) Step (b) remainder. -/
theorem norm_innerStepB_sub_limit_le {ε a bᵢ Θᵢ h₀' : ℝ} (hε : 0 < ε) (hΘᵢ : 0 < Θᵢ)
    (hh₀' : h₀' < 0) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    let ξᵢ := (-h₀') / (ε * Θᵢ)
    ‖(∑ n ∈ Finset.range N,
        (innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
          innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n)) -
      (-ε * a * singleLoopTrapLimit ξᵢ) • fzC‖ ≤
      |ε * a| / (12 * (ξᵢ + N)) * ‖fzC‖ := by
  intro ξᵢ
  have hξᵢ : 0 < ξᵢ := div_pos (neg_pos.mpr hh₀') (mul_pos hε hΘᵢ)
  rw [sum_innerAvgDeltaZ_sub_discrete_eq hε hΘᵢ hh₀' fzC Aᵢ N, ← sub_smul]
  have hdiff : -ε * a * singleLoopTrapSum ξᵢ N - -ε * a * singleLoopTrapLimit ξᵢ =
      -(ε * a) * (singleLoopTrapSum ξᵢ N - singleLoopTrapLimit ξᵢ) := by ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  have htrap := abs_singleLoopTrapSum_sub_limit_le hξᵢ N
  have hle : |ε * a| * |singleLoopTrapSum ξᵢ N - singleLoopTrapLimit ξᵢ| * ‖fzC‖ ≤
      |ε * a| * (1 / (12 * (ξᵢ + N))) * ‖fzC‖ := by gcongr
  exact hle.trans_eq (by ring)

/-- Asymptotic $N \to \infty$ convergence of the inner ($G_i$) Step (b) remainder. -/
theorem tendsto_innerStepB {ε a bᵢ Θᵢ h₀' : ℝ} (hε : 0 < ε) (hΘᵢ : 0 < Θᵢ) (hh₀' : h₀' < 0)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N,
        (innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
          innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n))
      atTop (𝓝 ((-ε * a * singleLoopTrapLimit ((-h₀') / (ε * Θᵢ))) • fzC)) := by
  have hξᵢ : 0 < (-h₀') / (ε * Θᵢ) := div_pos (neg_pos.mpr hh₀') (mul_pos hε hΘᵢ)
  exact (((tendsto_singleLoopTrapSum hξᵢ).const_mul (-ε * a)).smul_const fzC).congr fun N ↦
    (sum_innerAvgDeltaZ_sub_discrete_eq hε hΘᵢ hh₀' fzC Aᵢ N).symm

end TrapezoidalStepB

end Papers.arxiv_2306_05765
