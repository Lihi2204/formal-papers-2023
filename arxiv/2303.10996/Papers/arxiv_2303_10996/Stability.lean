module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Ashyani, Yu-Heng Wu, Huan-Wei Hsu,
   Torbjörn E. M. Nordling, "An analysis of $\mathbb{P}$-invariance and dynamical compensation
   properties from a control perspective", arXiv:2303.10996 (v1),
   https://arxiv.org/abs/2303.10996v1, DOI: https://doi.org/10.1186/s12859-024-05718-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10996.Models
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Equilibrium Points, Jacobian Eigenvalues, and Local Stability

This module formalizes Section 3.1 (`\label{append:dc_modified_phase}`, Eqs. (5)–(12)) of
Ashyani, Wu, Hsu, and Nordling (`arXiv:2303.10996v1`):

1. Exact computation and classification of the two equilibria `E₁ = (-d / b, 0)` and
   `E₂ = (r, (d + b r) / (s r (1 - l)))` for constant positive inputs `r, d > 0` and
   `0 < l < 1`, showing `E₁` has negative first coordinate while `E₂` lies in `(0, ∞)²`.
2. The Jacobian matrix `J(y, z)`, its Fréchet derivative
   verification, trace, determinant, and characteristic polynomial.
3. Local saddle instability at `E₁` with eigenvalues `λ₁ = b > 0` and `λ₂ = -c(d + b r)/b < 0`,
   nonlinear Lyapunov instability (`not_isLyapunovStable_E1`), together with an explicit
   divergent trajectory on `{z = 0}` and proof that `E₂` is not globally asymptotically stable
   on `ℝ²` (`not_isGloballyAsymptoticallyStable_E2`).
4. Local stability at `E₂` across all three discriminant regimes `τ² - 4 δ = 0`, `< 0`, `> 0`
   (`τ < 0`, `δ > 0`), Hurwitz stability of `J(E₂)`, and local asymptotic / exponential
   stability of `E₂` for the nonlinear adaptive PI ODE system.

## Main declarations

- `equilibrium1`, `equilibrium2`, `eq_equilibrium1_or_equilibrium2`,
  `eq_equilibrium1_of_l_eq_one`: equilibria and classification.
- `adaptivePIJacobian`, `hasFDerivAt_adaptivePIField`, `hasFDerivAt_adaptivePIFieldVec`:
  Jacobian matrix and Fréchet derivatives.
- `eigenvalues_E1`, `eigenvalues_E1_signs`, `not_isHurwitzStable_E1`, `not_isLyapunovStable_E1`,
  `divergent_trajectory_on_z_eq_zero`, `not_isGloballyAsymptoticallyStable_E2`,
  `not_isGloballyAsymptoticallyStable_E2_nonneg`: saddle at `E₁` and non-global stability of `E₂`.
- `tauE2`, `deltaE2`, `re_neg_of_quadratic_cases`, `eigenvalues_E2_trichotomy`,
  `isHurwitzStable_adaptivePIJacobian_E2`, `isLocallyAsymptoticallyStable_E2`,
  `locallyExpStable_E2`: stability analysis of `E₂`.

## Source correspondence

- `elsarticle-template-num_single_column.tex`, Section 3.1.

## Formalization Notes

- Section 3.1 (line 422) describes `E₂` as "a globally stable equilibrium point" on the basis of
  the eigenvalues of `J(E₂)`. On the full state space `ℝ²`, `E₂` is locally exponentially
  asymptotically stable (`locallyExpStable_E2`), whereas `E₁ = (-d/b, 0)` is a distinct equilibrium
  and trajectories starting on `{z = 0}` with `y(0) > -d/b` diverge exponentially
  (`divergent_trajectory_on_z_eq_zero`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_10996

open Set Filter Topology

/-- First equilibrium `E₁ = (-d / b, 0)` of the adaptive PI system. -/
noncomputable def equilibrium1 (P : AdaptivePI) (d : ℝ) : ℝ × ℝ :=
  (-d / P.b, 0)

@[simp]
theorem equilibrium1_def (P : AdaptivePI) (d : ℝ) :
    equilibrium1 P d = (-d / P.b, 0) := by
  simp [equilibrium1]

/-- Second (interior) equilibrium `E₂ = (r, (d + b r) / (s r (1 - l)))` of the adaptive PI
system. -/
noncomputable def equilibrium2 (P : AdaptivePI) (r d : ℝ) : ℝ × ℝ :=
  (r, (d + P.b * r) / (P.s * r * (1 - P.l)))

@[simp]
theorem equilibrium2_def (P : AdaptivePI) (r d : ℝ) :
    equilibrium2 P r d = (r, (d + P.b * r) / (P.s * r * (1 - P.l))) := by
  simp [equilibrium2]

/-- `E₁` is an equilibrium of `adaptivePIField` whenever `b ≠ 0`. -/
theorem isEquilibrium_equilibrium1 (P : AdaptivePI) (hb : P.b ≠ 0) (r d : ℝ) :
    adaptivePIField P r d (equilibrium1 P d) = (0, 0) := by
  ext <;> simp only [adaptivePIField_fst, adaptivePIField_snd, equilibrium1]
  · field_simp
    ring
  · ring

/-- `E₂` is an equilibrium of `adaptivePIField` whenever `s ≠ 0`, `r ≠ 0`, and `l ≠ 1`. -/
theorem isEquilibrium_equilibrium2 (P : AdaptivePI) (hs : P.s ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (hl : P.l ≠ 1) (d : ℝ) :
    adaptivePIField P r d (equilibrium2 P r d) = (0, 0) := by
  have hl' : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl.symm
  ext <;> simp only [adaptivePIField_fst, adaptivePIField_snd, equilibrium2]
  · field_simp
    ring
  · ring

/-- Every equilibrium `(y, z)` of `adaptivePIField` (for `b, c, s, r ≠ 0` and `l ≠ 1`) equals
either `E₁` or `E₂`. -/
theorem eq_equilibrium1_or_equilibrium2 (P : AdaptivePI) (hb : P.b ≠ 0) (hc : P.c ≠ 0)
    (hs : P.s ≠ 0) {r : ℝ} (hr : r ≠ 0) (hl : P.l ≠ 1) {d y z : ℝ}
    (heq : adaptivePIField P r d (y, z) = (0, 0)) :
    (y, z) = equilibrium1 P d ∨ (y, z) = equilibrium2 P r d := by
  have h1 : P.b * y + d + P.s * z * (P.l * r - y) = 0 := by
    simpa only [adaptivePIField_fst] using congrArg Prod.fst heq
  have h2 : -P.c * z * (r - y) = 0 := by
    simpa only [adaptivePIField_snd] using congrArg Prod.snd heq
  have hz_or_y : z = 0 ∨ y = r := by
    have hprod : P.c * (z * (r - y)) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hc0 | hzy
    · exact False.elim (hc hc0)
    · rcases mul_eq_zero.mp hzy with hz0 | hry
      · exact Or.inl hz0
      · exact Or.inr (sub_eq_zero.mp hry).symm
  rcases hz_or_y with hz0 | hyr
  · left
    have hy : y = -d / P.b := by
      rw [hz0] at h1
      have : P.b * y = -d := by linarith
      field_simp
      linarith
    simp [equilibrium1, hy, hz0]
  · right
    have hl' : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl.symm
    have hz : z = (d + P.b * r) / (P.s * r * (1 - P.l)) := by
      rw [hyr] at h1
      have hlin : P.s * r * (1 - P.l) * z = d + P.b * r := by linarith
      field_simp
      linarith
    simp [equilibrium2, hyr, hz]

/-- Under positive parameters `b > 0` and `d > 0`, the first coordinate of `E₁` is strictly
negative (`y₁ = -d / b < 0`). -/
theorem equilibrium1_fst_neg (P : AdaptivePI) (hb : 0 < P.b) {d : ℝ} (hd : 0 < d) :
    (equilibrium1 P d).1 < 0 := by
  simp only [equilibrium1]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hb

/-- Under positive parameters `b, s, r, d > 0` and `0 < l < 1`, both coordinates of `E₂` are
strictly positive. -/
theorem equilibrium2_pos (P : AdaptivePI) (hb : 0 < P.b) (hs : 0 < P.s) (hl : P.l < 1)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    0 < (equilibrium2 P r d).1 ∧ 0 < (equilibrium2 P r d).2 := by
  refine ⟨hr, ?_⟩
  simp only [equilibrium2]
  exact div_pos (by positivity) (mul_pos (mul_pos hs hr) (sub_pos.mpr hl))

/-- When `l = 1` and `b, r, d > 0`, `c ≠ 0`, there is no finite interior equilibrium with `z ≠ 0`:
every equilibrium of `adaptivePIField` must equal `E₁ = (-d / b, 0)` (Section 3.1, line 371). -/
theorem eq_equilibrium1_of_l_eq_one (P : AdaptivePI) (hb : 0 < P.b) (hc : P.c ≠ 0)
    (hl : P.l = 1) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) {y z : ℝ}
    (heq : adaptivePIField P r d (y, z) = (0, 0)) :
    (y, z) = equilibrium1 P d := by
  have h1 : P.b * y + d + P.s * z * (P.l * r - y) = 0 := by
    simpa only [adaptivePIField_fst] using congrArg Prod.fst heq
  have h2 : -P.c * z * (r - y) = 0 := by
    simpa only [adaptivePIField_snd] using congrArg Prod.snd heq
  have hprod : P.c * (z * (r - y)) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hc0 | hzy
  · exact False.elim (hc hc0)
  · rcases mul_eq_zero.mp hzy with hz0 | hry
    · have hy : y = -d / P.b := by
        rw [hz0] at h1
        have hb0 : P.b ≠ 0 := hb.ne'
        field_simp
        linarith
      simp [equilibrium1, hy, hz0]
    · have hyr : y = r := (sub_eq_zero.mp hry).symm
      rw [hyr, hl, one_mul, sub_self, mul_zero, add_zero] at h1
      exfalso
      linarith [mul_pos hb hr]

/-- The Jacobian matrix `J(y, z)` of the adaptive PI vector field: `[[b - s z, s(l r - y)], [c
z, -c(r - y)]]`. -/
def adaptivePIJacobian (P : AdaptivePI) (r y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then P.b - P.s * z else P.s * (P.l * r - y))
    else (if j = 0 then P.c * z else -P.c * (r - y))

@[simp]
theorem adaptivePIJacobian_zero_zero (P : AdaptivePI) (r y z : ℝ) :
    adaptivePIJacobian P r y z 0 0 = P.b - P.s * z := by
  simp [adaptivePIJacobian]

@[simp]
theorem adaptivePIJacobian_zero_one (P : AdaptivePI) (r y z : ℝ) :
    adaptivePIJacobian P r y z 0 1 = P.s * (P.l * r - y) := by
  simp [adaptivePIJacobian]

@[simp]
theorem adaptivePIJacobian_one_zero (P : AdaptivePI) (r y z : ℝ) :
    adaptivePIJacobian P r y z 1 0 = P.c * z := by
  simp [adaptivePIJacobian]

@[simp]
theorem adaptivePIJacobian_one_one (P : AdaptivePI) (r y z : ℝ) :
    adaptivePIJacobian P r y z 1 1 = -P.c * (r - y) := by
  simp [adaptivePIJacobian]

/-- Vector field `adaptivePIField` on `Fin 2 → ℝ` for interfacing with matrix Jacobians. -/
def adaptivePIFieldVec (P : AdaptivePI) (r d : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then P.b * v 0 + d + P.s * v 1 * (P.l * r - v 0)
    else -P.c * v 1 * (r - v 0)

/-- `adaptivePIJacobian P r (v 0) (v 1)` is the exact Fréchet derivative of `adaptivePIFieldVec`
at `v : Fin 2 → ℝ`. -/
theorem hasFDerivAt_adaptivePIFieldVec (P : AdaptivePI) (r d : ℝ) (v : Fin 2 → ℝ) :
    HasFDerivAt (adaptivePIFieldVec P r d)
      (LinearMap.toContinuousLinearMap (adaptivePIJacobian P r (v 0) (v 1)).mulVecLin) v := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let f0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    P.b • p0 + ((P.s * v 1) • (-p0) + (P.l * r - v 0) • (P.s • p1))
  let f1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (-P.c * v 1) • (-p0) + (r - v 0) • ((-P.c) • p1)
  have hpi : HasFDerivAt
      (fun w : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then P.b * w 0 + d + P.s * w 1 * (P.l * r - w 0)
        else -P.c * w 1 * (r - w 0))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then f0 else f1) v := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) p0 v := p0.hasFDerivAt
      have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) p1 v := p1.hasFDerivAt
      have hlin : HasFDerivAt (fun w : Fin 2 → ℝ ↦ P.b * w 0 + d) (P.b • p0) v := by
        simpa using (h0.const_mul P.b).add_const d
      have hmul : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (P.s * w 1) * (P.l * r - w 0))
          ((P.s * v 1) • (-p0) + (P.l * r - v 0) • (P.s • p1)) v :=
        (h1.const_mul P.s).mul (h0.const_sub (P.l * r))
      exact hlin.add hmul
    · have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) p0 v := p0.hasFDerivAt
      have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) p1 v := p1.hasFDerivAt
      exact (h1.const_mul (-P.c)).mul (h0.const_sub r)
  have hL :
      LinearMap.toContinuousLinearMap (adaptivePIJacobian P r (v 0) (v 1)).mulVecLin =
        ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then f0 else f1 := by
    ext w i
    fin_cases i <;>
      simp [p0, p1, f0, f1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, adaptivePIJacobian] <;>
      ring
  rw [hL]
  exact hpi

/-- `ODE.prodMatrixCLM (adaptivePIJacobian P r p.1 p.2)` is the exact Fréchet derivative of
`adaptivePIField P r d` at `p : ℝ × ℝ`. -/
theorem hasFDerivAt_adaptivePIField (P : AdaptivePI) (r d : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (adaptivePIField P r d)
      (ODE.prodMatrixCLM (adaptivePIJacobian P r p.1 p.2)) p := by
  have hfun : adaptivePIField P r d = fun w : ℝ × ℝ ↦
      (P.b * w.1 + d + P.s * w.2 * (P.l * r - w.1), -P.c * w.2 * (r - w.1)) :=
    funext (adaptivePIField_apply P r d)
  rw [hfun]
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hf1_lin : HasFDerivAt (fun w : ℝ × ℝ ↦ P.b * w.1 + d)
      (P.b • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa using (h1.const_mul P.b).add_const d
  have hf1_mul : HasFDerivAt (fun w : ℝ × ℝ ↦ (P.s * w.2) * (P.l * r - w.1))
      ((P.s * p.2) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (P.l * r - p.1) • (P.s • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (h2.const_mul P.s).mul (h1.const_sub (P.l * r))
  have hf2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (-P.c * w.2) * (r - w.1))
      ((-P.c * p.2) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (r - p.1) • ((-P.c) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (h2.const_mul (-P.c)).mul (h1.const_sub r)
  have hprod := (hf1_lin.add hf1_mul).prodMk hf2
  convert hprod using 1
  apply ContinuousLinearMap.ext
  intro v
  ext <;>
    simp [ODE.prodMatrixCLM_apply, adaptivePIJacobian] <;>
    ring

/-- The adaptive PI vector field `adaptivePIField P r d` is `C¹` everywhere on `ℝ × ℝ`. -/
theorem contDiffAt_adaptivePIField (P : AdaptivePI) (r d : ℝ) (p : ℝ × ℝ) :
    ContDiffAt ℝ 1 (adaptivePIField P r d) p := by
  have hfun : adaptivePIField P r d = fun w : ℝ × ℝ ↦
      (P.b * w.1 + d + P.s * w.2 * (P.l * r - w.1), -P.c * w.2 * (r - w.1)) :=
    funext (adaptivePIField_apply P r d)
  rw [hfun]
  have hf1 : ContDiffAt ℝ 1
      (fun w : ℝ × ℝ ↦ P.b * w.1 + d + P.s * w.2 * (P.l * r - w.1)) p := by
    fun_prop
  have hf2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ -P.c * w.2 * (r - w.1)) p := by
    fun_prop
  exact hf1.prodMk hf2

/-- Trace of `J(y, z)`. -/
theorem trace_adaptivePIJacobian (P : AdaptivePI) (r y z : ℝ) :
    (adaptivePIJacobian P r y z).trace = P.b - P.s * z - P.c * (r - y) := by
  simp [Matrix.trace, Fin.sum_univ_two, adaptivePIJacobian]
  ring

/-- Determinant of `J(y, z)`: `c (z (s r (1 - l)) - b (r - y))`. -/
theorem det_adaptivePIJacobian (P : AdaptivePI) (r y z : ℝ) :
    (adaptivePIJacobian P r y z).det = P.c * (z * (P.s * r * (1 - P.l)) - P.b * (r - y)) := by
  simp [Matrix.det_fin_two, adaptivePIJacobian]
  ring

/-- The characteristic roots of `J(y, z)` satisfy the quadratic formula in Eq. (8). -/
theorem isPlanarCharRoot_adaptivePIJacobian_iff (P : AdaptivePI) (r y z : ℝ) (μ : ℂ) :
    ((adaptivePIJacobian P r y z).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ ^ 2 - ((P.b - P.s * z - P.c * (r - y) : ℝ) : ℂ) * μ +
        ((P.c * (z * (P.s * r * (1 - P.l)) - P.b * (r - y)) : ℝ) : ℂ) = 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  have htr : adaptivePIJacobian P r y z 0 0 + adaptivePIJacobian P r y z 1 1 =
      P.b - P.s * z - P.c * (r - y) := by
    simp [adaptivePIJacobian]
    ring
  have hdet : adaptivePIJacobian P r y z 0 0 * adaptivePIJacobian P r y z 1 1 -
      adaptivePIJacobian P r y z 0 1 * adaptivePIJacobian P r y z 1 0 =
      P.c * (z * (P.s * r * (1 - P.l)) - P.b * (r - y)) := by
    simp [adaptivePIJacobian]
    ring
  rw [htr, hdet]

/-- Jacobian at `E₁ = (-d / b, 0)` is upper triangular with diagonal entries `b` and
`-c (d + b r) / b` (Eq. (9)). -/
theorem eigenvalues_E1 (P : AdaptivePI) (hb : P.b ≠ 0) (r d : ℝ) (μ : ℂ) :
    ((adaptivePIJacobian P r (equilibrium1 P d).1 (equilibrium1 P d).2).map
      Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (P.b : ℂ) ∨ μ = ((-P.c * (d + P.b * r) / P.b : ℝ) : ℂ) := by
  rw [isPlanarCharRoot_adaptivePIJacobian_iff]
  simp only [equilibrium1]
  have h1 : P.b - P.s * 0 - P.c * (r - -d / P.b) =
      P.b + (-P.c * (d + P.b * r) / P.b) := by
    field_simp
    ring
  have h2 : P.c * (0 * (P.s * r * (1 - P.l)) - P.b * (r - -d / P.b)) =
      P.b * (-P.c * (d + P.b * r) / P.b) := by
    field_simp
    ring
  rw [h1, h2]
  push_cast
  have hfac :
      μ ^ 2 - ((P.b : ℂ) + ((-P.c : ℂ) * ((d : ℂ) + (P.b : ℂ) * (r : ℂ)) / (P.b : ℂ))) * μ +
        (P.b : ℂ) * ((-P.c : ℂ) * ((d : ℂ) + (P.b : ℂ) * (r : ℂ)) / (P.b : ℂ)) =
        (μ - (P.b : ℂ)) * (μ - ((-P.c : ℂ) * ((d : ℂ) + (P.b : ℂ) * (r : ℂ)) / (P.b : ℂ))) := by
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Under positive `b, c, r, d > 0`, the two eigenvalues at `E₁` have opposite signs
(`b > 0` and `-c (d + b r) / b < 0`), confirming `E₁` is a saddle point (Eq. (9)). -/
theorem eigenvalues_E1_signs (P : AdaptivePI) (hb : 0 < P.b) (hc : 0 < P.c)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    0 < P.b ∧ -P.c * (d + P.b * r) / P.b < 0 := by
  refine ⟨hb, div_neg_of_neg_of_pos ?_ hb⟩
  have hpos : 0 < P.c * (d + P.b * r) := by positivity
  linarith

/-- `E₁` is a saddle point (one positive eigenvalue `b > 0` and one negative eigenvalue
`-c(d + b r)/b < 0`) and hence `J(E₁)` is not Hurwitz stable. -/
theorem not_isHurwitzStable_E1 (P : AdaptivePI) (hb : 0 < P.b) (hc : 0 < P.c)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ¬ (adaptivePIJacobian P r (equilibrium1 P d).1 (equilibrium1 P d).2).IsHurwitzStable := by
  intro hH
  have hdet_pos : 0 < (adaptivePIJacobian P r (equilibrium1 P d).1 (equilibrium1 P d).2).det := by
    simpa using hH.det_pos_of_even (by decide : Even (Fintype.card (Fin 2)))
  rw [det_adaptivePIJacobian] at hdet_pos
  simp only [equilibrium1] at hdet_pos
  have hneg_div : (-d) / P.b < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hb
  have hpos1 : 0 < r - (-d) / P.b := by linarith
  have hpos2 : 0 < P.c * (P.b * (r - (-d) / P.b)) := mul_pos hc (mul_pos hb hpos1)
  linarith

/-- Nonlinear saddle instability at `E₁`: since `det(J(E₁)) = -c (d + b r) < 0` and the vector
field is `C¹`, `E₁` is not Lyapunov stable for `adaptivePIField`. -/
theorem not_isLyapunovStable_E1 (P : AdaptivePI) (hb : 0 < P.b) (hc : 0 < P.c)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ¬ ODE.IsLyapunovStable (adaptivePIField P r d) (equilibrium1 P d) := by
  have hf0 : adaptivePIField P r d (equilibrium1 P d) = 0 :=
    isEquilibrium_equilibrium1 P hb.ne' r d
  have hdet :
      (adaptivePIJacobian P r (equilibrium1 P d).1 (equilibrium1 P d).2).det < 0 := by
    rw [det_adaptivePIJacobian]
    simp only [equilibrium1]
    have hneg_div : (-d) / P.b < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hb
    have hpos1 : 0 < r - (-d) / P.b := by linarith
    have hpos2 : 0 < P.c * (P.b * (r - (-d) / P.b)) := mul_pos hc (mul_pos hb hpos1)
    linarith
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf0
    (contDiffAt_adaptivePIField P r d (equilibrium1 P d))
    (hasFDerivAt_adaptivePIField P r d (equilibrium1 P d)) hdet

/-- Exact trace `τ = (d + b l r) / (r (l - 1))` of `J(E₂)` (Eq. (11)). -/
noncomputable def tauE2 (P : AdaptivePI) (r d : ℝ) : ℝ :=
  (d + P.b * P.l * r) / (r * (P.l - 1))

@[simp]
theorem tauE2_def (P : AdaptivePI) (r d : ℝ) :
    tauE2 P r d = (d + P.b * P.l * r) / (r * (P.l - 1)) := by
  simp [tauE2]

/-- Exact determinant `δ = c (d + b r)` of `J(E₂)` (Eq. (12)). -/
def deltaE2 (P : AdaptivePI) (r d : ℝ) : ℝ :=
  P.c * (d + P.b * r)

@[simp]
theorem deltaE2_def (P : AdaptivePI) (r d : ℝ) :
    deltaE2 P r d = P.c * (d + P.b * r) := by
  simp [deltaE2]

/-- Trace of `J(E₂)` equals `tauE2` when `s ≠ 0`, `r ≠ 0`, and `l ≠ 1`. -/
theorem trace_adaptivePIJacobian_E2 (P : AdaptivePI) (hs : P.s ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (hl : P.l ≠ 1) (d : ℝ) :
    (adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2).trace =
      tauE2 P r d := by
  have hl1 : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl.symm
  have hl2 : P.l - 1 ≠ 0 := sub_ne_zero.mpr hl
  rw [trace_adaptivePIJacobian]
  simp only [equilibrium2, tauE2]
  field_simp
  ring

/-- Determinant of `J(E₂)` equals `deltaE2` when `s ≠ 0`, `r ≠ 0`, and `l ≠ 1`. -/
theorem det_adaptivePIJacobian_E2 (P : AdaptivePI) (hs : P.s ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (hl : P.l ≠ 1) (d : ℝ) :
    (adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2).det =
      deltaE2 P r d := by
  have hl1 : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl.symm
  rw [det_adaptivePIJacobian]
  simp only [equilibrium2, deltaE2]
  field_simp
  ring

/-- When `b, l, r, d > 0` and `l < 1`, the trace `τ` at `E₂` is strictly negative. -/
theorem tauE2_neg (P : AdaptivePI) (hb : 0 < P.b) (hl0 : 0 < P.l) (hl1 : P.l < 1)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    tauE2 P r d < 0 := by
  simp only [tauE2]
  exact div_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg hr (sub_neg.mpr hl1))

/-- When `b, c, r, d > 0`, the determinant `δ` at `E₂` is strictly positive. -/
theorem deltaE2_pos (P : AdaptivePI) (hb : 0 < P.b) (hc : 0 < P.c)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    0 < deltaE2 P r d := by
  simp only [deltaE2]
  positivity

/-- Three-regime eigenvalue stability lemma (Section 3.1, cases `(1) τ² - 4 δ = 0`,
`(2) τ² - 4 δ < 0`, and `(3) τ² - 4 δ > 0`): whenever `τ < 0` and `0 < δ`, every complex root `μ`
of `μ² - τ μ + δ = 0` satisfies `μ.re < 0`. -/
theorem re_neg_of_quadratic_cases {τ δ : ℝ} (hτ : τ < 0) (hδ : 0 < δ) {μ : ℂ}
    (hroot : μ ^ 2 - (τ : ℂ) * μ + (δ : ℂ) = 0) :
    μ.re < 0 := by
  rcases lt_trichotomy (τ ^ 2 - 4 * δ) 0 with hneg | hzero | hpos
  · -- Case (2): τ² - 4 δ < 0 (complex conjugate eigenvalues with real part τ / 2)
    have him : (μ ^ 2 - (τ : ℂ) * μ + (δ : ℂ)).im = 0 := congrArg Complex.im hroot
    simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at him
    have hfac : μ.im * (2 * μ.re - τ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with him0 | hre0
    · have hre : (μ ^ 2 - (τ : ℂ) * μ + (δ : ℂ)).re = 0 := congrArg Complex.re hroot
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, him0, mul_zero, sub_zero] at hre
      nlinarith [sq_nonneg (2 * μ.re - τ)]
    · linarith
  · -- Case (1): τ² - 4 δ = 0 (repeated real root μ = τ / 2)
    have hsq : (μ - ((τ / 2 : ℝ) : ℂ)) ^ 2 = 0 := by
      have hδeq : (δ : ℂ) = ((τ / 2 : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast (by linarith : δ = (τ / 2) ^ 2)
      calc
        (μ - ((τ / 2 : ℝ) : ℂ)) ^ 2
            = μ ^ 2 - (τ : ℂ) * μ + ((τ / 2 : ℝ) : ℂ) ^ 2 := by
                push_cast
                ring
        _ = μ ^ 2 - (τ : ℂ) * μ + (δ : ℂ) := by rw [← hδeq]
        _ = 0 := hroot
    have hμ : μ = ((τ / 2 : ℝ) : ℂ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hμ, Complex.ofReal_re]
    linarith
  · -- Case (3): τ² - 4 δ > 0 (distinct negative real roots since |τ| > √(τ² - 4 δ))
    set s : ℝ := Real.sqrt (τ ^ 2 - 4 * δ)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = τ ^ 2 - 4 * δ := Real.sq_sqrt hpos.le
    have hs_lt : s < -τ := by
      have h1 : s ^ 2 < (-τ) ^ 2 := by linarith
      nlinarith
    have hfac : (μ - (((τ + s) / 2 : ℝ) : ℂ)) * (μ - (((τ - s) / 2 : ℝ) : ℂ)) = 0 := by
      have hprod_eq : (((τ + s) / 2 : ℝ) : ℂ) * (((τ - s) / 2 : ℝ) : ℂ) = (δ : ℂ) := by
        exact_mod_cast (by linarith : ((τ + s) / 2) * ((τ - s) / 2) = δ)
      calc
        (μ - (((τ + s) / 2 : ℝ) : ℂ)) * (μ - (((τ - s) / 2 : ℝ) : ℂ))
            = μ ^ 2 - (τ : ℂ) * μ + (((τ + s) / 2 : ℝ) : ℂ) * (((τ - s) / 2 : ℝ) : ℂ) := by
                push_cast
                ring
        _ = μ ^ 2 - (τ : ℂ) * μ + (δ : ℂ) := by rw [hprod_eq]
        _ = 0 := hroot
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hμ : μ = (((τ + s) / 2 : ℝ) : ℂ) := sub_eq_zero.mp h1
      rw [hμ, Complex.ofReal_re]
      linarith
    · have hμ : μ = (((τ - s) / 2 : ℝ) : ℂ) := sub_eq_zero.mp h2
      rw [hμ, Complex.ofReal_re]
      linarith

/-- Whenever `P.IsPositive`, `P.l < 1`, `r > 0`, and `d > 0`, the Jacobian `J(E₂)` at the
interior equilibrium `E₂` is Hurwitz stable. -/
theorem isHurwitzStable_adaptivePIJacobian_E2 (P : AdaptivePI) (hP : P.IsPositive)
    (hl : P.l < 1) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2).IsHurwitzStable := by
  obtain ⟨hb, hc, hl0, hs⟩ := P.isPositive_iff.mp hP
  rw [Matrix.isHurwitzStable_fin_two_iff,
    trace_adaptivePIJacobian_E2 P hs.ne' hr.ne' hl.ne d,
    det_adaptivePIJacobian_E2 P hs.ne' hr.ne' hl.ne d]
  exact ⟨tauE2_neg P hb hl0 hl hr hd, deltaE2_pos P hb hc hr hd⟩

/-- Nonlinear local exponential asymptotic stability of `E₂`: under positive parameters and
`0 < l < 1`, every solution starting sufficiently close to `E₂` converges exponentially to `E₂`
as `t → ∞`. -/
theorem locallyExpStable_E2 (P : AdaptivePI) (hP : P.IsPositive) (hl : P.l < 1)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    let x₀ : Fin 2 → ℝ := ![(equilibrium2 P r d).1, (equilibrium2 P r d).2]
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → (Fin 2 → ℝ),
        ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (adaptivePIFieldVec P r d (x t)) (Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < 1 ∧ ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  intro x₀
  obtain ⟨hb, hc, hl0, hs⟩ := P.isPositive_iff.mp hP
  have hf0 : adaptivePIFieldVec P r d x₀ = 0 := by
    have heq := isEquilibrium_equilibrium2 P hs.ne' hr.ne' hl.ne d
    have heq1 := congrArg Prod.fst heq
    rw [← Prod.mk.eta (p := equilibrium2 P r d), adaptivePIField_fst] at heq1
    have heq2 := congrArg Prod.snd heq
    rw [← Prod.mk.eta (p := equilibrium2 P r d), adaptivePIField_snd] at heq2
    ext i
    fin_cases i
    · simpa [adaptivePIFieldVec, x₀] using heq1
    · simp [adaptivePIFieldVec, x₀]
  have hfderiv :
      HasFDerivAt (adaptivePIFieldVec P r d)
        (LinearMap.toContinuousLinearMap
          (adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2).mulVecLin)
        x₀ :=
    hasFDerivAt_adaptivePIFieldVec P r d x₀
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable
    zero_lt_one hf0 hfderiv (isHurwitzStable_adaptivePIJacobian_E2 P hP hl hr hd)

/-- Exact exponential divergence along the invariant line `{z = 0}`: for any `y₀ > -d / b`,
the solution `(y(t), z(t)) = (-d / b + (y₀ + d / b) exp(b t), 0)` satisfies the adaptive PI ODE
for all `t ∈ ℝ` and grows without bound as `t → ∞`, showing `E₂` is not globally asymptotically
stable on `ℝ²`. -/
theorem divergent_trajectory_on_z_eq_zero (P : AdaptivePI) (hb : 0 < P.b) (r d y₀ : ℝ) :
    let y : ℝ → ℝ := fun t ↦ -d / P.b + (y₀ + d / P.b) * Real.exp (P.b * t)
    IsAdaptivePISol P (fun _ ↦ r) (fun _ ↦ d) y (fun _ ↦ 0) ∧
      y 0 = y₀ ∧
      ∀ t : ℝ, y t - (-d / P.b) = (y₀ + d / P.b) * Real.exp (P.b * t) := by
  intro y
  rw [isAdaptivePISol_iff]
  refine ⟨fun t ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have hlin : HasDerivAt (fun τ : ℝ ↦ P.b * τ) P.b t := by
      simpa using (hasDerivAt_id t).const_mul P.b
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (P.b * τ)) (Real.exp (P.b * t) * P.b) t :=
      (Real.hasDerivAt_exp (P.b * t)).comp t hlin
    have hy : HasDerivAt y ((y₀ + d / P.b) * (Real.exp (P.b * t) * P.b)) t :=
      (hexp.const_mul (y₀ + d / P.b)).const_add (-d / P.b)
    convert hy using 1
    simp only [y]
    have hb0 : P.b ≠ 0 := hb.ne'
    field_simp
    ring
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simp only [y, mul_zero, Real.exp_zero, mul_one]
    ring
  · intro t
    simp [y]

/-- Three-regime eigenvalue classification at `E₂` (Section 3.1, Eqs. (10)–(12)):
under positive parameters and `0 < l < 1`, `J(E₂)` is either a stable focus (`τ² < 4 δ`),
a stable node (`4 δ < τ²`), or a degenerate stable node (`τ² = 4 δ`), with explicit eigenvalues
`(τ ± √(τ² - 4 δ)) / 2` having strictly negative real part. -/
theorem eigenvalues_E2_trichotomy (P : AdaptivePI) (hP : P.IsPositive) (hl : P.l < 1)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    let J := adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2
    let τ := tauE2 P r d
    let δ := deltaE2 P r d
    (τ ^ 2 < 4 * δ ∧
      ∃ ω > 0, ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ⟨τ / 2, ω⟩ ∨ μ = ⟨τ / 2, -ω⟩) ∨
    (4 * δ < τ ^ 2 ∧
      ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
        ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∨
    (τ ^ 2 = 4 * δ ∧
      ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = ((τ / 2 : ℝ) : ℂ)) := by
  intro J τ δ
  obtain ⟨hb, hc, hl0, hs⟩ := P.isPositive_iff.mp hP
  have htr : J.trace = τ := trace_adaptivePIJacobian_E2 P hs.ne' hr.ne' hl.ne d
  have hdet : J.det = δ := det_adaptivePIJacobian_E2 P hs.ne' hr.ne' hl.ne d
  have htr' : J.trace < 0 := by
    rw [htr]
    exact tauE2_neg P hb hl0 hl hr hd
  have hdet' : 0 < J.det := by
    rw [hdet]
    exact deltaE2_pos P hb hc hr hd
  simpa [htr, hdet] using ODE.charpoly_finTwo_hurwitz_trichotomy htr' hdet'

/-- Nonlinear local asymptotic stability of `E₂` in `(y, z) ∈ ℝ × ℝ` coordinates via
`ODE.IsLocallyAsymptoticallyStable`. -/
theorem isLocallyAsymptoticallyStable_E2 (P : AdaptivePI) (hP : P.IsPositive) (hl : P.l < 1)
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ODE.IsLocallyAsymptoticallyStable (adaptivePIField P r d) (equilibrium2 P r d) := by
  obtain ⟨hb, hc, hl0, hs⟩ := P.isPositive_iff.mp hP
  have hf0 : adaptivePIField P r d (equilibrium2 P r d) = 0 :=
    isEquilibrium_equilibrium2 P hs.ne' hr.ne' hl.ne d
  have hf' : HasFDerivAt (adaptivePIField P r d)
      (ODE.prodMatrixCLM (adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2))
      (equilibrium2 P r d) :=
    hasFDerivAt_adaptivePIField P r d (equilibrium2 P r d)
  have htr :
      (adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2).trace < 0 := by
    rw [trace_adaptivePIJacobian_E2 P hs.ne' hr.ne' hl.ne d]
    exact tauE2_neg P hb hl0 hl hr hd
  have hdet :
      0 < (adaptivePIJacobian P r (equilibrium2 P r d).1 (equilibrium2 P r d).2).det := by
    rw [det_adaptivePIJacobian_E2 P hs.ne' hr.ne' hl.ne d]
    exact deltaE2_pos P hb hc hr hd
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0 hf' htr hdet

/-- On `{z = 0}`, any trajectory starting with `y₀ > -d / b` diverges to `+∞` as `t → ∞`. -/
theorem divergent_trajectory_tendsto_atTop (P : AdaptivePI) (hb : 0 < P.b) {d y₀ : ℝ}
    (hy₀ : -d / P.b < y₀) :
    Tendsto (fun t ↦ -d / P.b + (y₀ + d / P.b) * Real.exp (P.b * t)) atTop atTop := by
  have hpos : 0 < y₀ + d / P.b := by
    rw [neg_div] at hy₀
    linarith
  have hexp : Tendsto (fun t ↦ Real.exp (P.b * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
  exact tendsto_const_nhds.add_atTop (hexp.const_mul_atTop hpos)

/-- Counterexample to the claim in Section 3.1 (line 422) that `E₂` is globally stable on `ℝ²`:
`E₁` is a stationary equilibrium solution (`z = 0`) that does not converge to `E₂`, and every
trajectory on `{z = 0}` with `y₀ > -d / b` (in particular with positive initial output `y₀ > 0`)
diverges exponentially to `+∞`. -/
theorem not_isGloballyAsymptoticallyStable_E2 (P : AdaptivePI) (hP : P.IsPositive)
    (hl : P.l < 1) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ¬ ODE.IsGloballyAsymptoticallyStableIn (adaptivePIField P r d) univ (equilibrium2 P r d) := by
  intro hglob
  obtain ⟨hb, hc, hl0, hs⟩ := P.isPositive_iff.mp hP
  have hsol : ODE.IsGlobalForwardODESol (adaptivePIField P r d) univ
      (equilibrium1 P d) (fun _ ↦ equilibrium1 P d) := by
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    rw [isEquilibrium_equilibrium1 P hb.ne' r d]
    exact hasDerivWithinAt_const t (Ici 0) (equilibrium1 P d)
  have htend := hglob.2.2 (fun _ ↦ equilibrium1 P d) hsol trivial
  have heq : equilibrium1 P d = equilibrium2 P r d :=
    tendsto_nhds_unique tendsto_const_nhds htend
  have hfst : (equilibrium1 P d).1 = (equilibrium2 P r d).1 := congrArg Prod.fst heq
  have hneg := equilibrium1_fst_neg P hb hd
  have hpos := (equilibrium2_pos P hb hs hl hr hd).1
  linarith

/-- Even restricted to the nonnegative orthant `{(y, z) | y ≥ 0 ∧ z ≥ 0}`, `E₂` is not globally
asymptotically stable: the trajectory starting at `(1, 0)` has `z(t) = 0` and
`y(t) = -d / b + (1 + d / b) exp(b t) → +∞`, contradicting convergence to `E₂`. -/
theorem not_isGloballyAsymptoticallyStable_E2_nonneg (P : AdaptivePI) (hP : P.IsPositive)
    {r d : ℝ} (hd : 0 < d) :
    ¬ ODE.IsGloballyAsymptoticallyStableIn (adaptivePIField P r d)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (equilibrium2 P r d) := by
  intro hglob
  obtain ⟨hb, _, _, _⟩ := P.isPositive_iff.mp hP
  let y : ℝ → ℝ := fun t ↦ -d / P.b + (1 + d / P.b) * Real.exp (P.b * t)
  let x : ℝ → ℝ × ℝ := fun t ↦ (y t, 0)
  have htraj := divergent_trajectory_on_z_eq_zero P hb r d 1
  have hsol_y := (isAdaptivePISol_iff P (fun _ ↦ r) (fun _ ↦ d) y (fun _ ↦ 0)).mp htraj.1
  have hx0 : x 0 = (1, 0) := Prod.ext htraj.2.1 rfl
  have hsol : ODE.IsGlobalForwardODESol (adaptivePIField P r d) univ (x 0) x := by
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    have hd1 := (hsol_y t).1
    have hd2 := (hsol_y t).2
    have hprod : HasDerivAt x (adaptivePIField P r d (x t)) t := by
      simpa only [x, adaptivePIField_apply] using hd1.prodMk hd2
    exact hprod.hasDerivWithinAt
  have hx_mem : x 0 ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    rw [hx0]
    exact ⟨zero_le_one, le_rfl⟩
  have htend : Tendsto x atTop (𝓝 (equilibrium2 P r d)) := hglob.2.2 x hsol hx_mem
  have htend_fst : Tendsto y atTop (𝓝 (equilibrium2 P r d).1) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have hlt : -d / P.b < 1 := by
    have hneg : -d / P.b < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hb
    linarith
  have htop : Tendsto y atTop atTop := divergent_trajectory_tendsto_atTop P hb hlt
  have hev1 : ∀ᶠ t in atTop, y t < (equilibrium2 P r d).1 + 1 :=
    htend_fst.eventually (gt_mem_nhds (lt_add_one _))
  have hev2 : ∀ᶠ t in atTop, (equilibrium2 P r d).1 + 1 < y t :=
    htop.eventually (eventually_gt_atTop _)
  obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
  linarith

end Papers.arxiv_2303_10996
