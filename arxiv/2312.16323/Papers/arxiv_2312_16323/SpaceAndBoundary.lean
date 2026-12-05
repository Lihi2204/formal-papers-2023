module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Papers.arxiv_2312_16323.MomentsAndJinXin
public import Papers.arxiv_2312_16323.Systems2D
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Volume Space Discretizations, Stability, Boundary Conditions, and Neumann Extrapolation

Formalizes Section 4.3 (: finite-volume transport operators, first-,
second-, and fourth-order fluxes `\Phi^1, \Phi^2, \Phi^4`, conservation, polynomial exactness,
Taylor asymptotic consistency orders, and Table 1 forward-Euler CFL stability limits),
Section 4.4 (: boundary distribution reconstruction, second-order
diffusive flux extrapolation, Remark 3 exact Navier-Stokes wall mass conservation, boundary flux
`\Phi^{2,*}`, and Table 2 interior-stencil admissibility), and Section 5.2 (second-order zero
normal-derivative boundary extrapolation `9/8 f_1 - 1/8 f_2`) of Wissocq and Abgrall
(`arXiv:2312.16323`), under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Sec. 4.3 (`main.tex:1083-1144`, `main.tex:1579`): `fvTransport`, `fvKineticTransport`,
    `fvDelta`, `fvFlux1`, `fvFlux2`, `fvFlux4`, `sum_Ico_fvTransport`, `fvTransport_fvFlux*_poly`,
    `fvTransport_fvFlux*_isBigO`, `fvFlux2_isBigO`, `fvFlux1_euler_cfl_iff`,
    `fvFlux2_euler_unstable`, `fvFlux4_euler_unstable`.
  - Sec. 4.4 (Fig. 2 , , Table 2 ,
    Remark 3, `main.tex:1146-1248`): `boundaryJinXinVar`, `boundaryDist`, `diffusiveFluxAt`,
    `boundaryDiffFluxExtrap`, `boundaryNormalFlux`, `boundaryFlux`, `nsDiff_row_zero`,
    `ns_boundaryFlux_mass_conservation`, `fvFlux2Boundary`, `BoundaryOrder`, `BoundaryInterface`,
    `boundaryInterfaceFlux`, `boundaryInterfaceFlux_interior_congr`.
  - Sec. 5.2 (`main.tex:1625-1628, 1654-1656`): `neumannZeroGradExtrap`,
    `neumannZeroGradExtrap_exact_quad`, `neumannZeroGradExtrap_taylor_isBigO`,
    `neumannZeroGradExtrap_zero_deriv_isBigO`, `neumannZeroGradExtrap_deriv_isBigO`.

## Formalization Notes

None.
-/

public section

open Matrix Asymptotics Filter
open scoped Topology Kronecker

namespace Papers.arxiv_2312_16323

/-! ### 1. Finite-Volume Transport, Numerical Fluxes, Conservation, and Polynomial Exactness -/

section SpaceDiscretization

/-- Finite-volume discrete transport operator `a δ_x^q F_k = (Φ a F k - Φ a F (k - 1)) / dx`. -/
noncomputable def fvTransport (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) (a dx : ℝ) (F : ℤ → ℝ) (k : ℤ) : ℝ :=
  (Φ a F k - Φ a F (k - 1)) / dx

lemma fvTransport_def (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) (a dx : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvTransport Φ a dx F k = (Φ a F k - Φ a F (k - 1)) / dx := by rfl

@[simp, grind =]
lemma fvTransport_apply (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) (a dx : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvTransport Φ a dx F k = (Φ a F k - Φ a F (k - 1)) / dx := by rfl

/-- Componentwise finite-volume kinetic transport vector `Λ δ_x^q F` at cell `idx`. -/
noncomputable def fvKineticTransport (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) {k p : ℕ} (v : Fin k → ℝ)
    (dx : ℝ) (F : ℤ → Fin k × Fin p → ℝ) (idx : ℤ) : Fin k × Fin p → ℝ :=
  fun ⟨w, r⟩ ↦ fvTransport Φ (v w) dx (fun m ↦ F m (w, r)) idx

lemma fvKineticTransport_def (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) {k p : ℕ} (v : Fin k → ℝ)
    (dx : ℝ) (F : ℤ → Fin k × Fin p → ℝ) (idx : ℤ) :
    fvKineticTransport Φ v dx F idx =
      fun ⟨w, r⟩ ↦ fvTransport Φ (v w) dx (fun m ↦ F m (w, r)) idx := by rfl

@[simp, grind =]
lemma fvKineticTransport_apply (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) {k p : ℕ} (v : Fin k → ℝ)
    (dx : ℝ) (F : ℤ → Fin k × Fin p → ℝ) (idx : ℤ) (w : Fin k) (r : Fin p) :
    fvKineticTransport Φ v dx F idx (w, r) =
      fvTransport Φ (v w) dx (fun m ↦ F m (w, r)) idx := by rfl

/-- Componentwise discrete derivative operator `δ_x^q F` at cell `idx`, vanishing at zero speed. -/
noncomputable def fvDelta (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) {k p : ℕ} (v : Fin k → ℝ)
    (dx : ℝ) (F : ℤ → Fin k × Fin p → ℝ) (idx : ℤ) : Fin k × Fin p → ℝ :=
  fun ⟨w, r⟩ ↦
    if v w = 0 then 0 else fvTransport Φ (v w) dx (fun m ↦ F m (w, r)) idx / v w

lemma fvDelta_def (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) {k p : ℕ} (v : Fin k → ℝ)
    (dx : ℝ) (F : ℤ → Fin k × Fin p → ℝ) (idx : ℤ) :
    fvDelta Φ v dx F idx = fun ⟨w, r⟩ ↦
      if v w = 0 then 0 else fvTransport Φ (v w) dx (fun m ↦ F m (w, r)) idx / v w := by rfl

@[simp, grind =]
lemma fvDelta_apply (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) {k p : ℕ} (v : Fin k → ℝ)
    (dx : ℝ) (F : ℤ → Fin k × Fin p → ℝ) (idx : ℤ) (w : Fin k) (r : Fin p) :
    fvDelta Φ v dx F idx (w, r) =
      if v w = 0 then 0 else fvTransport Φ (v w) dx (fun m ↦ F m (w, r)) idx / v w := by rfl

/-- Compatibility `Λ δ_x^q F = fvKineticTransport` for any flux vanishing at zero speed. -/
theorem kineticVelMatrix_mulVec_fvDelta (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ)
    (h0 : ∀ G m, Φ 0 G m = 0) {k p : ℕ} (v : Fin k → ℝ) (dx : ℝ)
    (F : ℤ → Fin k × Fin p → ℝ) (idx : ℤ) :
    kineticVelMatrix p v *ᵥ fvDelta Φ v dx F idx = fvKineticTransport Φ v dx F idx := by
  ext ⟨w, r⟩
  rw [kineticVelMatrix_mulVec, fvDelta_apply, fvKineticTransport_apply]
  by_cases hw : v w = 0
  · simp [hw, fvTransport_apply, h0]
  · simp only [hw, ite_false]; exact mul_div_cancel₀ _ hw

/-- First-order upwind numerical flux `Φ¹`. -/
noncomputable def fvFlux1 (a : ℝ) (F : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ a then a * F k else a * F (k + 1)

lemma fvFlux1_def (a : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvFlux1 a F k = if 0 ≤ a then a * F k else a * F (k + 1) := by rfl

@[simp, grind =]
lemma fvFlux1_apply (a : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvFlux1 a F k = if 0 ≤ a then a * F k else a * F (k + 1) := by rfl

/-- Second-order numerical flux `Φ²`. -/
noncomputable def fvFlux2 (a : ℝ) (F : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ a then
    a * ((1 / 3 : ℝ) * F (k + 1) + (5 / 6 : ℝ) * F k - (1 / 6 : ℝ) * F (k - 1))
  else
    a * (-(1 / 6 : ℝ) * F (k + 2) + (5 / 6 : ℝ) * F (k + 1) + (1 / 3 : ℝ) * F k)

lemma fvFlux2_def (a : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvFlux2 a F k =
      if 0 ≤ a then
        a * ((1 / 3 : ℝ) * F (k + 1) + (5 / 6 : ℝ) * F k - (1 / 6 : ℝ) * F (k - 1))
      else
        a * (-(1 / 6 : ℝ) * F (k + 2) + (5 / 6 : ℝ) * F (k + 1) + (1 / 3 : ℝ) * F k) := by rfl

@[simp, grind =]
lemma fvFlux2_apply (a : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvFlux2 a F k =
      if 0 ≤ a then a * (F (k + 1) / 3 + 5 / 6 * F k - F (k - 1) / 6)
      else a * (-(F (k + 2) / 6) + 5 / 6 * F (k + 1) + F k / 3) := by
  simp only [fvFlux2_def]; split_ifs <;> ring

/-- Fourth-order numerical flux `Φ⁴`. -/
noncomputable def fvFlux4 (a : ℝ) (F : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ a then
    a * ((1 / 4 : ℝ) * F (k + 1) + (13 / 12 : ℝ) * F k - (5 / 12 : ℝ) * F (k - 1) +
      (1 / 12 : ℝ) * F (k - 2))
  else
    a * ((1 / 12 : ℝ) * F (k + 3) - (5 / 12 : ℝ) * F (k + 2) + (13 / 12 : ℝ) * F (k + 1) +
      (1 / 4 : ℝ) * F k)

lemma fvFlux4_def (a : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvFlux4 a F k =
      if 0 ≤ a then
        a * ((1 / 4 : ℝ) * F (k + 1) + (13 / 12 : ℝ) * F k - (5 / 12 : ℝ) * F (k - 1) +
          (1 / 12 : ℝ) * F (k - 2))
      else
        a * ((1 / 12 : ℝ) * F (k + 3) - (5 / 12 : ℝ) * F (k + 2) + (13 / 12 : ℝ) * F (k + 1) +
          (1 / 4 : ℝ) * F k) := by rfl

@[simp, grind =]
lemma fvFlux4_apply (a : ℝ) (F : ℤ → ℝ) (k : ℤ) :
    fvFlux4 a F k =
      if 0 ≤ a then a * (F (k + 1) / 4 + 13 / 12 * F k - 5 / 12 * F (k - 1) + F (k - 2) / 12)
      else a * (F (k + 3) / 12 - 5 / 12 * F (k + 2) + 13 / 12 * F (k + 1) + F k / 4) := by
  simp only [fvFlux4_def]; split_ifs <;> ring

theorem fvFlux1_zero_vel (F : ℤ → ℝ) (k : ℤ) : fvFlux1 0 F k = 0 := by simp
theorem fvFlux2_zero_vel (F : ℤ → ℝ) (k : ℤ) : fvFlux2 0 F k = 0 := by simp
theorem fvFlux4_zero_vel (F : ℤ → ℝ) (k : ℤ) : fvFlux4 0 F k = 0 := by simp

/-- Telescoping finite-volume conservation identity on `[l, u)`. -/
theorem sum_Ico_fvTransport (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) (a dx : ℝ) (F : ℤ → ℝ)
    {l u : ℤ} (hlu : l ≤ u) :
    ∑ k ∈ Finset.Ico l u, fvTransport Φ a dx F k =
      (Φ a F (u - 1) - Φ a F (l - 1)) / dx := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hlu
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : l ≤ l + (n : ℤ) := by omega
    have hIco : Finset.Ico l (l + ((n + 1 : ℕ) : ℤ)) =
        insert (l + (n : ℤ)) (Finset.Ico l (l + (n : ℤ))) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : l + (n : ℤ) ∉ Finset.Ico l (l + (n : ℤ)) := by simp
    rw [hIco, Finset.sum_insert hnot, ih hle, fvTransport_apply,
      show l + ((n + 1 : ℕ) : ℤ) - 1 = l + (n : ℤ) by omega]
    ring

/-- Periodic shift equivariance for `fvFlux1`, `fvFlux2`, and `fvFlux4`. -/
theorem fvFlux1_periodic (a : ℝ) {F : ℤ → ℝ} {N : ℤ} (hF : ∀ k, F (k + N) = F k) (k : ℤ) :
    fvFlux1 a F (k + N) = fvFlux1 a F k := by
  simp only [fvFlux1_def, show k + N + 1 = k + 1 + N by omega, hF]

theorem fvFlux2_periodic (a : ℝ) {F : ℤ → ℝ} {N : ℤ} (hF : ∀ k, F (k + N) = F k) (k : ℤ) :
    fvFlux2 a F (k + N) = fvFlux2 a F k := by
  simp only [fvFlux2_def, show k + N + 1 = k + 1 + N by omega,
    show k + N - 1 = k - 1 + N by omega, show k + N + 2 = k + 2 + N by omega, hF]

theorem fvFlux4_periodic (a : ℝ) {F : ℤ → ℝ} {N : ℤ} (hF : ∀ k, F (k + N) = F k) (k : ℤ) :
    fvFlux4 a F (k + N) = fvFlux4 a F k := by
  simp only [fvFlux4_def, show k + N + 1 = k + 1 + N by omega,
    show k + N - 1 = k - 1 + N by omega, show k + N - 2 = k - 2 + N by omega,
    show k + N + 2 = k + 2 + N by omega, show k + N + 3 = k + 3 + N by omega, hF]

/-- Periodic sum over one period `[l, l + N)` vanishes whenever boundary fluxes match. -/
theorem sum_Ico_fvTransport_periodic (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ) (a dx : ℝ) (F : ℤ → ℝ)
    {l N : ℤ} (hN : 0 ≤ N) (hPer : Φ a F (l + N - 1) = Φ a F (l - 1)) :
    ∑ k ∈ Finset.Ico l (l + N), fvTransport Φ a dx F k = 0 := by
  rw [sum_Ico_fvTransport Φ a dx F (by omega), hPer, sub_self, zero_div]

theorem sum_Ico_fvFlux1_periodic (a dx : ℝ) {F : ℤ → ℝ} {l N : ℤ} (hN : 0 ≤ N)
    (hPer : ∀ k, F (k + N) = F k) :
    ∑ k ∈ Finset.Ico l (l + N), fvTransport fvFlux1 a dx F k = 0 :=
  sum_Ico_fvTransport_periodic fvFlux1 a dx F hN <| by
    rw [show l + N - 1 = (l - 1) + N by omega, fvFlux1_periodic a hPer]

theorem sum_Ico_fvFlux2_periodic (a dx : ℝ) {F : ℤ → ℝ} {l N : ℤ} (hN : 0 ≤ N)
    (hPer : ∀ k, F (k + N) = F k) :
    ∑ k ∈ Finset.Ico l (l + N), fvTransport fvFlux2 a dx F k = 0 :=
  sum_Ico_fvTransport_periodic fvFlux2 a dx F hN <| by
    rw [show l + N - 1 = (l - 1) + N by omega, fvFlux2_periodic a hPer]

theorem sum_Ico_fvFlux4_periodic (a dx : ℝ) {F : ℤ → ℝ} {l N : ℤ} (hN : 0 ≤ N)
    (hPer : ∀ k, F (k + N) = F k) :
    ∑ k ∈ Finset.Ico l (l + N), fvTransport fvFlux4 a dx F k = 0 :=
  sum_Ico_fvTransport_periodic fvFlux4 a dx F hN <| by
    rw [show l + N - 1 = (l - 1) + N by omega, fvFlux4_periodic a hPer]

/-- Projected telescoping conservation for `fvKineticTransport` over `[l, u)`. -/
theorem kineticProjector_mulVec_sum_Ico_fvKineticTransport (Φ : ℝ → (ℤ → ℝ) → ℤ → ℝ)
    {k p : ℕ} (v : Fin k → ℝ) (dx : ℝ) (F : ℤ → Fin k × Fin p → ℝ) {l u : ℤ}
    (hlu : l ≤ u) (r : Fin p) :
    (kineticProjector k p *ᵥ (∑ idx ∈ Finset.Ico l u, fvKineticTransport Φ v dx F idx)) r =
      ∑ w : Fin k,
        (Φ (v w) (fun m ↦ F m (w, r)) (u - 1) -
          Φ (v w) (fun m ↦ F m (w, r)) (l - 1)) / dx := by
  rw [kineticProjector_mulVec]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Finset.sum_apply, fvKineticTransport_apply]
  exact sum_Ico_fvTransport Φ (v w) dx (fun m ↦ F m (w, r)) hlu

private lemma poly_eval_sum {n : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ n) (y : ℝ) :
    P.eval y = ∑ i ∈ Finset.range (n + 1), P.coeff i * y ^ i := by
  conv_lhs => rw [P.as_sum_range' (n + 1) (Nat.lt_succ_of_le hP)]
  change Polynomial.evalRingHom y _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.eval_monomial]

private lemma poly_deriv_eval_sum {n : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ n) (y : ℝ) :
    P.derivative.eval y =
      ∑ i ∈ Finset.range n, (i + 1 : ℝ) * P.coeff (i + 1) * y ^ i := by
  conv_lhs => rw [P.as_sum_range' (n + 1) (Nat.lt_succ_of_le hP)]
  rw [Polynomial.derivative_sum]
  change Polynomial.evalRingHom y _ = _
  rw [map_sum, Finset.sum_range_succ']
  simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_monomial,
    Polynomial.eval_monomial, Nat.cast_zero, mul_zero, zero_mul, add_zero,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exactness of `fvTransport fvFlux1` on polynomials of degree `≤ 1`. -/
theorem fvTransport_fvFlux1_poly (a x : ℝ) {h : ℝ} (hh : h ≠ 0) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ 1) (k : ℤ) :
    fvTransport fvFlux1 a h (fun m ↦ P.eval (x + m * h)) k =
      a * P.derivative.eval (x + k * h) := by
  have hev : ∀ m : ℤ, P.eval (x + m * h) = P.coeff 0 + P.coeff 1 * (x + m * h) := fun m ↦ by
    rw [poly_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hdev : P.derivative.eval (x + k * h) = P.coeff 1 := by
    rw [poly_deriv_eval_sum hP, Finset.sum_range_one]; ring
  simp only [fvTransport_apply, fvFlux1_def, hev, hdev, Int.cast_sub, Int.cast_add, Int.cast_one]
  split_ifs <;> · field_simp; ring

/-- Exactness of `fvTransport fvFlux2` on polynomials of degree `≤ 3`. -/
theorem fvTransport_fvFlux2_poly (a x : ℝ) {h : ℝ} (hh : h ≠ 0) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ 3) (k : ℤ) :
    fvTransport fvFlux2 a h (fun m ↦ P.eval (x + m * h)) k =
      a * P.derivative.eval (x + k * h) := by
  have hev : ∀ m : ℤ,
      P.eval (x + m * h) =
        P.coeff 0 + P.coeff 1 * (x + m * h) + P.coeff 2 * (x + m * h) ^ 2 +
          P.coeff 3 * (x + m * h) ^ 3 := fun m ↦ by
    rw [poly_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; ring
  have hdev : P.derivative.eval (x + k * h) =
      P.coeff 1 + 2 * P.coeff 2 * (x + k * h) + 3 * P.coeff 3 * (x + k * h) ^ 2 := by
    rw [poly_deriv_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; ring
  simp only [fvTransport_apply, fvFlux2_def, hev, hdev, Int.cast_sub, Int.cast_add, Int.cast_one]
  split_ifs <;> · field_simp; ring

/-- Exactness of `fvTransport fvFlux4` on polynomials of degree `≤ 4`. -/
theorem fvTransport_fvFlux4_poly (a x : ℝ) {h : ℝ} (hh : h ≠ 0) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ 4) (k : ℤ) :
    fvTransport fvFlux4 a h (fun m ↦ P.eval (x + m * h)) k =
      a * P.derivative.eval (x + k * h) := by
  have hev : ∀ m : ℤ,
      P.eval (x + m * h) =
        P.coeff 0 + P.coeff 1 * (x + m * h) + P.coeff 2 * (x + m * h) ^ 2 +
          P.coeff 3 * (x + m * h) ^ 3 + P.coeff 4 * (x + m * h) ^ 4 := fun m ↦ by
    rw [poly_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hdev : P.derivative.eval (x + k * h) =
      P.coeff 1 + 2 * P.coeff 2 * (x + k * h) + 3 * P.coeff 3 * (x + k * h) ^ 2 +
        4 * P.coeff 4 * (x + k * h) ^ 3 := by
    rw [poly_deriv_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; ring
  simp only [fvTransport_apply, fvFlux4_def, hev, hdev, Int.cast_sub, Int.cast_add, Int.cast_one]
  split_ifs <;> · field_simp; ring

end SpaceDiscretization

/-! ### 2. Asymptotic Taylor Consistency of `Φ¹`, `Φ²`, and `Φ⁴` -/

section TaylorConsistency

private lemma taylor_shift_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ n f) (x c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) -
      ∑ m ∈ Finset.range n, (((Nat.factorial m : ℝ)⁻¹ * c ^ m * h ^ m)) •
        iteratedDeriv m f x) =O[𝓝 0]
      fun h : ℝ ↦ h ^ n := by
  have hT := taylor_isLittleO_univ (f := f) (x₀ := x) (n := n) hf
  have htend : Filter.Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 0) (𝓝 x) := by
    have h1 : Filter.Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 (0 : ℝ)) (𝓝 (x + c * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    simpa using h1
  have hcomp : (fun h : ℝ ↦ f (x + c * h) - taylorWithinEval f n Set.univ x (x + c * h)) =O[
      𝓝 (0 : ℝ)] fun h ↦ (c * h) ^ n :=
    (hT.comp_tendsto htend).isBigO.congr_right fun h ↦ by simp
  have hpow : (fun h : ℝ ↦ ((c * h) ^ n : ℝ)) =O[𝓝 (0 : ℝ)] fun h ↦ h ^ n := by
    rw [show (fun h : ℝ ↦ (c * h) ^ n) = (c ^ n) • (fun h : ℝ ↦ h ^ n) by ext h; simp [mul_pow]]
    exact (isBigO_refl _ _).const_smul_left _
  have hrem := hcomp.trans hpow
  have hlast : (fun h : ℝ ↦ ((Nat.factorial n : ℝ)⁻¹ * c ^ n * h ^ n) •
      iteratedDeriv n f x) =O[𝓝 0] fun h ↦ h ^ n := by
    rw [show (fun h : ℝ ↦ ((Nat.factorial n : ℝ)⁻¹ * c ^ n * h ^ n) • iteratedDeriv n f x) =
        fun h ↦ h ^ n • (((Nat.factorial n : ℝ)⁻¹ * c ^ n) • iteratedDeriv n f x) by
      ext h; rw [smul_smul]; ring_nf]
    rw [Asymptotics.isBigO_iff]
    exact ⟨‖((Nat.factorial n : ℝ)⁻¹ * c ^ n) • iteratedDeriv n f x‖,
      Filter.Eventually.of_forall fun h ↦ by rw [norm_smul, mul_comm]⟩
  convert hrem.add hlast using 1
  ext h
  have hpoly : taylorWithinEval f n Set.univ x (x + c * h) =
      (∑ m ∈ Finset.range n,
        ((Nat.factorial m : ℝ)⁻¹ * c ^ m * h ^ m) • iteratedDeriv m f x) +
        ((Nat.factorial n : ℝ)⁻¹ * c ^ n * h ^ n) • iteratedDeriv n f x := by
    rw [taylor_within_apply, Finset.sum_range_succ]
    simp only [iteratedDerivWithin_univ, add_sub_cancel_left, mul_pow]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; ring_nf
    · ring_nf
  rw [hpoly]; abel

private lemma isBigO_real_div_self_nhdsNE {g : ℝ → ℝ} {m : ℕ}
    (hg : g =O[𝓝 (0 : ℝ)] fun h ↦ h ^ (m + 1)) :
    (fun h : ℝ ↦ g h / h) =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ m := by
  have hg' : g =O[𝓝[≠] (0 : ℝ)] fun h ↦ h ^ (m + 1) := hg.mono nhdsWithin_le_nhds
  have hinv : (fun h : ℝ ↦ h⁻¹) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h⁻¹ := isBigO_refl _ _
  refine (hinv.mul hg').congr' (Filter.Eventually.of_forall fun h ↦ by ring) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  simp [pow_succ', hh0]

/-- First-order consistency of `fvTransport fvFlux1`: `O(h)` error as `h → 0`. -/
theorem fvTransport_fvFlux1_isBigO (a x : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (fun h : ℝ ↦ fvTransport fvFlux1 a h (fun k : ℤ ↦ f (x + k * h)) 0 - a * deriv f x) =O[
      𝓝[≠] 0] fun h ↦ h := by
  have h0 := (taylor_shift_isBigO hf x 0).const_mul_left a
  have h1 := (taylor_shift_isBigO hf x 1).const_mul_left a
  have hm1 := (taylor_shift_isBigO hf x (-1)).const_mul_left a
  have hnum : (fun h : ℝ ↦ (fvFlux1 a (fun k : ℤ ↦ f (x + k * h)) 0 -
      fvFlux1 a (fun k : ℤ ↦ f (x + k * h)) (-1)) - a * h * deriv f x) =O[𝓝 0]
      fun h ↦ h ^ 2 := by
    by_cases ha : 0 ≤ a
    · convert h0.sub hm1 using 1
      ext h; simp [ha, Finset.sum_range_succ, iteratedDeriv_one]; ring
    · convert h1.sub h0 using 1
      ext h; simp [ha, Finset.sum_range_succ, iteratedDeriv_one]; ring
  exact (isBigO_real_div_self_nhdsNE (m := 1) hnum).congr'
    (by filter_upwards [self_mem_nhdsWithin] with h hh
        have hh0 : h ≠ 0 := hh
        rw [fvTransport_apply, zero_sub, sub_div, mul_assoc, mul_comm h, ← mul_assoc,
          mul_div_cancel_right₀ _ hh0])
    (Filter.Eventually.of_forall fun h ↦ by simp)

/-- Second-order interface accuracy of `fvFlux2`: `Φ² - a f(x + h/2) = O(h^2)`. -/
theorem fvFlux2_isBigO (a x : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (fun h : ℝ ↦ fvFlux2 a (fun k : ℤ ↦ f (x + k * h)) 0 - a * f (x + h / 2)) =O[𝓝 0]
      fun h ↦ h ^ 2 := by
  have hm1 := (taylor_shift_isBigO hf x (-1)).const_mul_left (-(1 / 6 : ℝ) * a)
  have h0 := (taylor_shift_isBigO hf x 0).const_mul_left ((5 / 6 : ℝ) * a)
  have h0b := (taylor_shift_isBigO hf x 0).const_mul_left ((1 / 3 : ℝ) * a)
  have h1 := (taylor_shift_isBigO hf x 1).const_mul_left ((1 / 3 : ℝ) * a)
  have h1b := (taylor_shift_isBigO hf x 1).const_mul_left ((5 / 6 : ℝ) * a)
  have h2 := (taylor_shift_isBigO hf x 2).const_mul_left (-(1 / 6 : ℝ) * a)
  have hh := (taylor_shift_isBigO hf x (1 / 2)).const_mul_left a
  by_cases ha : 0 ≤ a
  · convert ((h1.add h0).add hm1).sub hh using 1
    ext h
    simp only [fvFlux2_def, ha, ite_true, Int.reduceSub, Int.cast_zero, zero_mul,
      add_zero, zero_add, Int.cast_one, one_mul, Int.cast_neg, neg_mul, Finset.sum_range_succ,
      Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one, mul_zero,
      smul_eq_mul, show x + 1 / 2 * h = x + h / 2 by ring]
    ring
  · convert ((h2.add h1b).add h0b).sub hh using 1
    ext h
    simp only [fvFlux2_def, ha, ite_false, Int.cast_zero, zero_mul, add_zero,
      zero_add, Int.cast_one, one_mul, Int.cast_ofNat, Finset.sum_range_succ,
      Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one, mul_zero,
      smul_eq_mul, show x + 1 / 2 * h = x + h / 2 by ring]
    ring

/-- Third-order superconvergence of `fvTransport fvFlux2`: `O(h^3)` truncation error as `h → 0`. -/
theorem fvTransport_fvFlux2_isBigO (a x : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    (fun h : ℝ ↦ fvTransport fvFlux2 a h (fun k : ℤ ↦ f (x + k * h)) 0 - a * deriv f x) =O[
      𝓝[≠] 0] fun h ↦ h ^ 3 := by
  have hm2 := taylor_shift_isBigO hf x (-2)
  have hm1 := taylor_shift_isBigO hf x (-1)
  have h0 := taylor_shift_isBigO hf x 0
  have h1 := taylor_shift_isBigO hf x 1
  have h2 := taylor_shift_isBigO hf x 2
  have hnum : (fun h : ℝ ↦ (fvFlux2 a (fun k : ℤ ↦ f (x + k * h)) 0 -
      fvFlux2 a (fun k : ℤ ↦ f (x + k * h)) (-1)) - a * h * deriv f x) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
    by_cases ha : 0 ≤ a
    · convert (((h1.const_mul_left ((1 / 3 : ℝ) * a)).add
          (h0.const_mul_left ((1 / 2 : ℝ) * a))).add (hm1.const_mul_left (-a))).add
          (hm2.const_mul_left ((1 / 6 : ℝ) * a)) using 1
      ext h
      simp only [fvFlux2_def, ha, ite_true, Int.reduceAdd, Int.reduceSub, Int.cast_zero,
        zero_mul, add_zero, zero_add, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
        Int.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
        iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, mul_zero, smul_eq_mul]
      ring
    · convert (((h2.const_mul_left (-(1 / 6 : ℝ) * a)).add (h1.const_mul_left a)).add
          (h0.const_mul_left (-(1 / 2 : ℝ) * a))).add
          (hm1.const_mul_left (-(1 / 3 : ℝ) * a)) using 1
      ext h
      simp only [fvFlux2_def, ha, ite_false, Int.reduceAdd, Int.reduceSub, Int.cast_zero,
        zero_mul, add_zero, zero_add, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
        Int.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
        iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, mul_zero, smul_eq_mul]
      ring
  exact (isBigO_real_div_self_nhdsNE (m := 3) hnum).congr'
    (by filter_upwards [self_mem_nhdsWithin] with h hh
        have hh0 : h ≠ 0 := hh
        rw [fvTransport_apply, zero_sub, sub_div, mul_assoc, mul_comm h, ← mul_assoc,
          mul_div_cancel_right₀ _ hh0])
    EventuallyEq.rfl

/-- Fourth-order consistency of `fvTransport fvFlux4`: `O(h^4)` truncation error as `h → 0`. -/
theorem fvTransport_fvFlux4_isBigO (a x : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) :
    (fun h : ℝ ↦ fvTransport fvFlux4 a h (fun k : ℤ ↦ f (x + k * h)) 0 - a * deriv f x) =O[
      𝓝[≠] 0] fun h ↦ h ^ 4 := by
  have hm3 := taylor_shift_isBigO hf x (-3)
  have hm2 := taylor_shift_isBigO hf x (-2)
  have hm1 := taylor_shift_isBigO hf x (-1)
  have h0 := taylor_shift_isBigO hf x 0
  have h1 := taylor_shift_isBigO hf x 1
  have h2 := taylor_shift_isBigO hf x 2
  have h3 := taylor_shift_isBigO hf x 3
  have hnum : (fun h : ℝ ↦ (fvFlux4 a (fun k : ℤ ↦ f (x + k * h)) 0 -
      fvFlux4 a (fun k : ℤ ↦ f (x + k * h)) (-1)) - a * h * deriv f x) =O[𝓝 0]
      fun h ↦ h ^ 5 := by
    by_cases ha : 0 ≤ a
    · convert ((((h1.const_mul_left ((1 / 4 : ℝ) * a)).add
          (h0.const_mul_left ((5 / 6 : ℝ) * a))).add (hm1.const_mul_left (-(3 / 2 : ℝ) * a))).add
          (hm2.const_mul_left ((1 / 2 : ℝ) * a))).add
          (hm3.const_mul_left (-(1 / 12 : ℝ) * a)) using 1
      ext h
      simp only [fvFlux4_def, ha, ite_true, Int.reduceAdd, Int.reduceSub, Int.cast_zero,
        zero_mul, add_zero, zero_add, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
        Int.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
        iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, mul_zero, smul_eq_mul]
      ring
    · convert ((((h3.const_mul_left ((1 / 12 : ℝ) * a)).add
          (h2.const_mul_left (-(1 / 2 : ℝ) * a))).add (h1.const_mul_left ((3 / 2 : ℝ) * a))).add
          (h0.const_mul_left (-(5 / 6 : ℝ) * a))).add
          (hm1.const_mul_left (-(1 / 4 : ℝ) * a)) using 1
      ext h
      simp only [fvFlux4_def, ha, ite_false, Int.reduceAdd, Int.reduceSub, Int.cast_zero,
        zero_mul, add_zero, zero_add, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
        Int.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
        iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, mul_zero, smul_eq_mul]
      ring
  exact (isBigO_real_div_self_nhdsNE (m := 4) hnum).congr'
    (by filter_upwards [self_mem_nhdsWithin] with h hh
        have hh0 : h ≠ 0 := hh
        rw [fvTransport_apply, zero_sub, sub_div, mul_assoc, mul_comm h, ← mul_assoc,
          mul_div_cancel_right₀ _ hh0])
    EventuallyEq.rfl

end TaylorConsistency

/-! ### 3. Von Neumann Stability for First-Order Euler (Table 1) -/

section VonNeumannStability

private lemma exp_ofReal_mul_I_re (t : ℝ) :
    (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t := by
  rw [Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
    ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma exp_ofReal_mul_I_im (t : ℝ) :
    (Complex.exp ((t : ℂ) * Complex.I)).im = Real.sin t := by
  rw [Complex.exp_mul_I, Complex.add_im, ← Complex.ofReal_cos, Complex.ofReal_im,
    ← Complex.ofReal_sin, Complex.mul_I_im, Complex.ofReal_re, zero_add]

private lemma exp_neg_mul_I_re (t : ℝ) :
    (Complex.exp ((-(t : ℂ)) * Complex.I)).re = Real.cos t := by
  rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, exp_ofReal_mul_I_re, Real.cos_neg]

private lemma exp_neg_mul_I_im (t : ℝ) :
    (Complex.exp ((-(t : ℂ)) * Complex.I)).im = -Real.sin t := by
  rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, exp_ofReal_mul_I_im, Real.sin_neg]

/-- Fourier symbol of the upwind transport operator `δ_x^1` (`a ≥ 0`) at phase `θ`. -/
noncomputable def fvSymbol1 (θ : ℝ) : ℂ := 1 - Complex.exp ((-(θ : ℂ)) * Complex.I)

lemma fvSymbol1_def (θ : ℝ) : fvSymbol1 θ = 1 - Complex.exp ((-(θ : ℂ)) * Complex.I) := by rfl

@[simp, grind =]
lemma fvSymbol1_apply (θ : ℝ) : fvSymbol1 θ = 1 - Complex.exp ((-(θ : ℂ)) * Complex.I) := by rfl

/-- Fourier symbol of the second-order transport operator `δ_x^2` (`a ≥ 0`) at phase `θ`. -/
noncomputable def fvSymbol2 (θ : ℝ) : ℂ :=
  (1 / 3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (1 / 2 : ℂ) -
    Complex.exp ((-(θ : ℂ)) * Complex.I) +
    (1 / 6 : ℂ) * Complex.exp ((-((2 * θ : ℝ) : ℂ)) * Complex.I)

lemma fvSymbol2_def (θ : ℝ) :
    fvSymbol2 θ = (1 / 3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (1 / 2 : ℂ) -
      Complex.exp ((-(θ : ℂ)) * Complex.I) +
      (1 / 6 : ℂ) * Complex.exp ((-((2 * θ : ℝ) : ℂ)) * Complex.I) := by rfl

@[simp, grind =]
lemma fvSymbol2_apply (θ : ℝ) :
    fvSymbol2 θ = (1 / 3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (1 / 2 : ℂ) -
      Complex.exp ((-(θ : ℂ)) * Complex.I) +
      (1 / 6 : ℂ) * Complex.exp ((-((2 * θ : ℝ) : ℂ)) * Complex.I) := by rfl

/-- Fourier symbol of the fourth-order transport operator `δ_x^4` (`a ≥ 0`) at phase `θ`. -/
noncomputable def fvSymbol4 (θ : ℝ) : ℂ :=
  (1 / 4 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (5 / 6 : ℂ) -
    (3 / 2 : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) +
    (1 / 2 : ℂ) * Complex.exp ((-((2 * θ : ℝ) : ℂ)) * Complex.I) -
    (1 / 12 : ℂ) * Complex.exp ((-((3 * θ : ℝ) : ℂ)) * Complex.I)

lemma fvSymbol4_def (θ : ℝ) :
    fvSymbol4 θ = (1 / 4 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (5 / 6 : ℂ) -
      (3 / 2 : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp ((-((2 * θ : ℝ) : ℂ)) * Complex.I) -
      (1 / 12 : ℂ) * Complex.exp ((-((3 * θ : ℝ) : ℂ)) * Complex.I) := by rfl

@[simp, grind =]
lemma fvSymbol4_apply (θ : ℝ) :
    fvSymbol4 θ = (1 / 4 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (5 / 6 : ℂ) -
      (3 / 2 : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp ((-((2 * θ : ℝ) : ℂ)) * Complex.I) -
      (1 / 12 : ℂ) * Complex.exp ((-((3 * θ : ℝ) : ℂ)) * Complex.I) := by rfl

private lemma fvSymbol1_re (θ : ℝ) : (fvSymbol1 θ).re = 1 - Real.cos θ := by
  rw [fvSymbol1_apply, Complex.sub_re, Complex.one_re, exp_neg_mul_I_re]

private lemma fvSymbol1_im (θ : ℝ) : (fvSymbol1 θ).im = Real.sin θ := by
  rw [fvSymbol1_apply, Complex.sub_im, Complex.one_im, exp_neg_mul_I_im]; ring

private lemma fvSymbol2_re (θ : ℝ) :
    (fvSymbol2 θ).re =
      (1 / 3 : ℝ) * Real.cos θ + 1 / 2 - Real.cos θ + (1 / 6 : ℝ) * Real.cos (2 * θ) := by
  rw [fvSymbol2_apply, Complex.add_re, Complex.sub_re, Complex.add_re,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
    show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, exp_ofReal_mul_I_re, exp_neg_mul_I_re,
    exp_neg_mul_I_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]

private lemma fvSymbol2_im (θ : ℝ) :
    (fvSymbol2 θ).im =
      (1 / 3 : ℝ) * Real.sin θ + Real.sin θ - (1 / 6 : ℝ) * Real.sin (2 * θ) := by
  rw [fvSymbol2_apply, Complex.add_im, Complex.sub_im, Complex.add_im,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
    show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, exp_ofReal_mul_I_im, exp_neg_mul_I_im,
    exp_neg_mul_I_im, show (1 / 2 : ℂ).im = 0 by norm_num]
  ring

private lemma fvSymbol4_re (θ : ℝ) :
    (fvSymbol4 θ).re = (1 / 4 : ℝ) * Real.cos θ + 5 / 6 - (3 / 2 : ℝ) * Real.cos θ +
      (1 / 2 : ℝ) * Real.cos (2 * θ) - (1 / 12 : ℝ) * Real.cos (3 * θ) := by
  rw [fvSymbol4_apply, Complex.sub_re, Complex.add_re, Complex.sub_re, Complex.add_re,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 12 : ℂ) = ((1 / 12 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    exp_ofReal_mul_I_re, exp_neg_mul_I_re, exp_neg_mul_I_re, exp_neg_mul_I_re,
    show (5 / 6 : ℂ).re = 5 / 6 by norm_num]

private lemma fvSymbol4_im (θ : ℝ) :
    (fvSymbol4 θ).im = (1 / 4 : ℝ) * Real.sin θ + (3 / 2 : ℝ) * Real.sin θ -
      (1 / 2 : ℝ) * Real.sin (2 * θ) + (1 / 12 : ℝ) * Real.sin (3 * θ) := by
  rw [fvSymbol4_apply, Complex.sub_im, Complex.add_im, Complex.sub_im, Complex.add_im,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 12 : ℂ) = ((1 / 12 : ℝ) : ℂ) by norm_num,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    exp_ofReal_mul_I_im, exp_neg_mul_I_im, exp_neg_mul_I_im, exp_neg_mul_I_im,
    show (5 / 6 : ℂ).im = 0 by norm_num]
  ring

/-- Exact link between `fvTransport fvFlux1` on Fourier modes and `fvSymbol1`. -/
theorem fvTransport_fvFlux1_cos_sin {a dt dx : ℝ} (ha : 0 ≤ a) (hdx : dx ≠ 0) (θ : ℝ) :
    Real.cos 0 - dt * fvTransport fvFlux1 a dx (fun k : ℤ ↦ Real.cos (k * θ)) 0 =
        (1 - ((a * dt / dx : ℝ) : ℂ) * fvSymbol1 θ).re ∧
      Real.sin 0 - dt * fvTransport fvFlux1 a dx (fun k : ℤ ↦ Real.sin (k * θ)) 0 =
        (1 - ((a * dt / dx : ℝ) : ℂ) * fvSymbol1 θ).im := by
  rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, fvSymbol1_re, fvSymbol1_im]
  simp only [fvTransport_apply, fvFlux1_def, ha, ite_true, Real.cos_zero, Real.sin_zero,
    Int.cast_zero, zero_mul, zero_sub, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    Real.cos_neg, Real.sin_neg]
  constructor
  · field_simp
  · field_simp; ring

/-- Exact link between `fvTransport fvFlux2` on Fourier modes and `fvSymbol2`. -/
theorem fvTransport_fvFlux2_cos_sin {a dt dx : ℝ} (ha : 0 ≤ a) (hdx : dx ≠ 0) (θ : ℝ) :
    Real.cos 0 - dt * fvTransport fvFlux2 a dx (fun k : ℤ ↦ Real.cos (k * θ)) 0 =
        (1 - ((a * dt / dx : ℝ) : ℂ) * fvSymbol2 θ).re ∧
      Real.sin 0 - dt * fvTransport fvFlux2 a dx (fun k : ℤ ↦ Real.sin (k * θ)) 0 =
        (1 - ((a * dt / dx : ℝ) : ℂ) * fvSymbol2 θ).im := by
  rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, fvSymbol2_re, fvSymbol2_im]
  simp only [fvTransport_apply, fvFlux2_def, ha, ite_true, Real.cos_zero, Real.sin_zero,
    Int.reduceAdd, Int.reduceSub, Int.cast_zero, zero_mul, Int.cast_one, one_mul,
    Int.cast_neg, Int.cast_ofNat, neg_mul, Real.cos_neg, Real.sin_neg]
  constructor <;> · field_simp; ring

/-- Exact link between `fvTransport fvFlux4` on Fourier modes and `fvSymbol4`. -/
theorem fvTransport_fvFlux4_cos_sin {a dt dx : ℝ} (ha : 0 ≤ a) (hdx : dx ≠ 0) (θ : ℝ) :
    Real.cos 0 - dt * fvTransport fvFlux4 a dx (fun k : ℤ ↦ Real.cos (k * θ)) 0 =
        (1 - ((a * dt / dx : ℝ) : ℂ) * fvSymbol4 θ).re ∧
      Real.sin 0 - dt * fvTransport fvFlux4 a dx (fun k : ℤ ↦ Real.sin (k * θ)) 0 =
        (1 - ((a * dt / dx : ℝ) : ℂ) * fvSymbol4 θ).im := by
  rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, fvSymbol4_re, fvSymbol4_im]
  simp only [fvTransport_apply, fvFlux4_def, ha, ite_true, Real.cos_zero, Real.sin_zero,
    Int.reduceAdd, Int.reduceSub, Int.cast_zero, zero_mul, Int.cast_one, one_mul,
    Int.cast_neg, Int.cast_ofNat, neg_mul, Real.cos_neg, Real.sin_neg]
  constructor <;> · field_simp; ring

/-- Forward Euler with `Φ¹` is linearly stable for all Fourier modes iff `0 ≤ λ ≤ 1`. -/
theorem fvFlux1_euler_cfl_iff (lam : ℝ) :
    (∀ θ : ℝ, ‖(1 : ℂ) - (lam : ℂ) * fvSymbol1 θ‖ ≤ 1) ↔ 0 ≤ lam ∧ lam ≤ 1 := by
  constructor
  · intro h
    have hre : ((1 : ℂ) - (lam : ℂ) * fvSymbol1 Real.pi).re = 1 - 2 * lam := by
      rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, fvSymbol1_re, Real.cos_pi]; ring
    have him : ((1 : ℂ) - (lam : ℂ) * fvSymbol1 Real.pi).im = 0 := by
      rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, fvSymbol1_im, Real.sin_pi]; ring
    have hn : ‖(1 : ℂ) - (lam : ℂ) * fvSymbol1 Real.pi‖ ^ 2 ≤ 1 := by
      nlinarith [h Real.pi, norm_nonneg ((1 : ℂ) - (lam : ℂ) * fvSymbol1 Real.pi)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him] at hn
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1⟩ θ
    have hsq : ‖(1 : ℂ) - (lam : ℂ) * fvSymbol1 θ‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, fvSymbol1_re,
        Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, fvSymbol1_im]
      have hid : (1 - lam * (1 - Real.cos θ)) * (1 - lam * (1 - Real.cos θ)) +
          (0 - lam * Real.sin θ) * (0 - lam * Real.sin θ) =
          1 - 2 * lam * (1 - lam) * (1 - Real.cos θ) -
            lam ^ 2 * (1 - (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      rw [hid, Real.cos_sq_add_sin_sq θ, sub_self, mul_zero, sub_zero]
      have : 0 ≤ 2 * lam * (1 - lam) * (1 - Real.cos θ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1))
          (sub_nonneg.mpr (Real.cos_le_one θ))
      linarith
    nlinarith [norm_nonneg ((1 : ℂ) - (lam : ℂ) * fvSymbol1 θ)]

private lemma one_sub_cos_witness {lam : ℝ} (hlam : 0 < lam) :
    let θ := min (1 : ℝ) (Real.sqrt (2 * lam))
    0 < 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ 1 / 2 ∧ 1 - Real.cos θ ≤ lam := by
  intro θ
  have hθ_pos : 0 < θ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hθ_lt_pi : θ < Real.pi := lt_of_le_of_lt hθ_le1 (by linarith [Real.two_le_pi])
  have hθ_le_sqrt : θ ≤ Real.sqrt (2 * lam) := min_le_right _ _
  have hcos_lt : Real.cos θ < 1 := by
    by_contra h; push Not at h
    have hcos1 : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) h
    have hsub := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos1] at hsub
    have hsin0 : Real.sin (θ / 2) = 0 := sq_eq_zero_iff.mp (by linarith)
    linarith [Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith) (by linarith)]
  have hhalf : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have hsub := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hsub
    linarith [Real.sin_sq_le_sq (x := θ / 2)]
  have hθ2_le1 : θ ^ 2 ≤ 1 := by nlinarith
  have hθ2_le_lam : θ ^ 2 ≤ 2 * lam := by
    calc θ ^ 2 ≤ (Real.sqrt (2 * lam)) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * lam)]
      _ = 2 * lam := Real.sq_sqrt (by positivity)
  exact ⟨sub_pos.mpr hcos_lt, by linarith, by linarith⟩

/-- Forward Euler with `Φ²` is unconditionally unstable for every `λ > 0`. -/
theorem fvFlux2_euler_unstable {lam : ℝ} (hlam : 0 < lam) :
    ∃ θ : ℝ, 1 < ‖(1 : ℂ) - (lam : ℂ) * fvSymbol2 θ‖ := by
  let θ := min (1 : ℝ) (Real.sqrt (2 * lam))
  obtain ⟨hc_pos, hc_half, hc_lam⟩ := one_sub_cos_witness hlam
  refine ⟨θ, ?_⟩
  have hsq : 1 < ‖(1 : ℂ) - (lam : ℂ) * fvSymbol2 θ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, fvSymbol2_re,
      Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, fvSymbol2_im]
    rw [show (1 / 3 : ℝ) * Real.cos θ + 1 / 2 - Real.cos θ + (1 / 6 : ℝ) * Real.cos (2 * θ) =
        (1 / 3 : ℝ) * (1 - Real.cos θ) ^ 2 by rw [Real.cos_two_mul]; ring,
      show (1 / 3 : ℝ) * Real.sin θ + Real.sin θ - (1 / 6 : ℝ) * Real.sin (2 * θ) =
        (1 / 3 : ℝ) * Real.sin θ * (4 - Real.cos θ) by rw [Real.sin_two_mul]; ring]
    set c := 1 - Real.cos θ
    have hsin2 : Real.sin θ ^ 2 = c * (2 - c) := by
      have hcs := Real.cos_sq_add_sin_sq θ; dsimp [c]; linarith
    have him_lb : (3 / 2 : ℝ) * c ≤ ((1 / 3 : ℝ) * Real.sin θ * (4 - Real.cos θ)) ^ 2 := by
      rw [show ((1 / 3 : ℝ) * Real.sin θ * (4 - Real.cos θ)) ^ 2 =
          (1 / 9 : ℝ) * Real.sin θ ^ 2 * (4 - Real.cos θ) ^ 2 by ring, hsin2]
      have h9 : (9 : ℝ) ≤ (4 - Real.cos θ) ^ 2 := by nlinarith
      nlinarith
    have hexp :
        (1 - lam * ((1 / 3 : ℝ) * c ^ 2)) * (1 - lam * ((1 / 3 : ℝ) * c ^ 2)) +
          (0 - lam * ((1 / 3 : ℝ) * Real.sin θ * (4 - Real.cos θ))) *
            (0 - lam * ((1 / 3 : ℝ) * Real.sin θ * (4 - Real.cos θ))) =
        1 + lam * c * ((3 / 2 : ℝ) * lam - (2 / 3 : ℝ) * c) +
          lam ^ 2 * (((1 / 3 : ℝ) * Real.sin θ * (4 - Real.cos θ)) ^ 2 - (3 / 2 : ℝ) * c) +
          lam ^ 2 * (1 / 9 : ℝ) * c ^ 4 := by ring
    rw [hexp]
    have ht1 : 0 < lam * c * ((3 / 2 : ℝ) * lam - (2 / 3 : ℝ) * c) :=
      mul_pos (mul_pos hlam hc_pos) (by linarith)
    have ht2 : 0 ≤ lam ^ 2 *
        (((1 / 3 : ℝ) * Real.sin θ * (4 - Real.cos θ)) ^ 2 - (3 / 2 : ℝ) * c) :=
      mul_nonneg (sq_nonneg lam) (by linarith)
    have ht3 : 0 ≤ lam ^ 2 * (1 / 9 : ℝ) * c ^ 4 := by positivity
    linarith
  nlinarith [norm_nonneg ((1 : ℂ) - (lam : ℂ) * fvSymbol2 θ)]

/-- Exact forward-Euler critical CFL = 0 for `Φ²`. -/
theorem fvFlux2_euler_cfl_iff (lam : ℝ) :
    (∀ θ : ℝ, ‖(1 : ℂ) - (lam : ℂ) * fvSymbol2 θ‖ ≤ 1) ↔ lam = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, by rintro rfl θ; simp⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hre : ((1 : ℂ) - (lam : ℂ) * fvSymbol2 Real.pi).re = 1 - 4 / 3 * lam := by
      rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, fvSymbol2_re,
        Real.cos_two_mul, Real.cos_pi]; ring
    have him : ((1 : ℂ) - (lam : ℂ) * fvSymbol2 Real.pi).im = 0 := by
      rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, fvSymbol2_im,
        Real.sin_two_mul, Real.sin_pi]; ring
    have hn : ‖(1 : ℂ) - (lam : ℂ) * fvSymbol2 Real.pi‖ ^ 2 ≤ 1 := by
      nlinarith [h Real.pi, norm_nonneg ((1 : ℂ) - (lam : ℂ) * fvSymbol2 Real.pi)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him] at hn
    nlinarith
  · obtain ⟨θ, hθ⟩ := fvFlux2_euler_unstable hgt; linarith [h θ]

/-- Forward Euler with `Φ⁴` is unconditionally unstable for every `λ > 0`. -/
theorem fvFlux4_euler_unstable {lam : ℝ} (hlam : 0 < lam) :
    ∃ θ : ℝ, 1 < ‖(1 : ℂ) - (lam : ℂ) * fvSymbol4 θ‖ := by
  let θ := min (1 : ℝ) (Real.sqrt (2 * lam))
  obtain ⟨hc_pos, hc_half, hc_lam⟩ := one_sub_cos_witness hlam
  refine ⟨θ, ?_⟩
  have hsq : 1 < ‖(1 : ℂ) - (lam : ℂ) * fvSymbol4 θ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, fvSymbol4_re,
      Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, fvSymbol4_im]
    rw [show (1 / 4 : ℝ) * Real.cos θ + 5 / 6 - (3 / 2 : ℝ) * Real.cos θ +
        (1 / 2 : ℝ) * Real.cos (2 * θ) - (1 / 12 : ℝ) * Real.cos (3 * θ) =
        (1 / 3 : ℝ) * (1 - Real.cos θ) ^ 3 by rw [Real.cos_two_mul, Real.cos_three_mul]; ring,
      show (1 / 4 : ℝ) * Real.sin θ + (3 / 2 : ℝ) * Real.sin θ -
        (1 / 2 : ℝ) * Real.sin (2 * θ) + (1 / 12 : ℝ) * Real.sin (3 * θ) =
        (1 / 3 : ℝ) * Real.sin θ * (5 - 3 * Real.cos θ + Real.cos θ ^ 2) by
        rw [Real.sin_two_mul, Real.sin_three_mul,
          show Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 by ring, Real.sin_sq]; ring]
    set c := 1 - Real.cos θ
    have hsin2 : Real.sin θ ^ 2 = c * (2 - c) := by
      have hcs := Real.cos_sq_add_sin_sq θ; dsimp [c]; linarith
    have him_lb : (3 / 2 : ℝ) * c ≤
        ((1 / 3 : ℝ) * Real.sin θ * (5 - 3 * Real.cos θ + Real.cos θ ^ 2)) ^ 2 := by
      have hpoly : 5 - 3 * Real.cos θ + Real.cos θ ^ 2 = 3 + c + c ^ 2 := by dsimp [c]; ring
      rw [show ((1 / 3 : ℝ) * Real.sin θ * (5 - 3 * Real.cos θ + Real.cos θ ^ 2)) ^ 2 =
          (1 / 9 : ℝ) * Real.sin θ ^ 2 * (3 + c + c ^ 2) ^ 2 by rw [hpoly]; ring, hsin2]
      have h9 : (9 : ℝ) ≤ (3 + c + c ^ 2) ^ 2 := by nlinarith [sq_nonneg c]
      nlinarith
    have hexp :
        (1 - lam * ((1 / 3 : ℝ) * c ^ 3)) * (1 - lam * ((1 / 3 : ℝ) * c ^ 3)) +
          (0 - lam * ((1 / 3 : ℝ) * Real.sin θ * (5 - 3 * Real.cos θ + Real.cos θ ^ 2))) *
            (0 - lam * ((1 / 3 : ℝ) * Real.sin θ * (5 - 3 * Real.cos θ + Real.cos θ ^ 2))) =
        1 + lam * c * ((3 / 2 : ℝ) * lam - (2 / 3 : ℝ) * c ^ 2) +
          lam ^ 2 * (((1 / 3 : ℝ) * Real.sin θ * (5 - 3 * Real.cos θ + Real.cos θ ^ 2)) ^ 2 -
            (3 / 2 : ℝ) * c) + lam ^ 2 * (1 / 9 : ℝ) * c ^ 6 := by ring
    rw [hexp]
    have hc2 : c ^ 2 ≤ c / 2 := by nlinarith
    have ht1 : 0 < lam * c * ((3 / 2 : ℝ) * lam - (2 / 3 : ℝ) * c ^ 2) :=
      mul_pos (mul_pos hlam hc_pos) (by linarith)
    have ht2 : 0 ≤ lam ^ 2 *
        (((1 / 3 : ℝ) * Real.sin θ * (5 - 3 * Real.cos θ + Real.cos θ ^ 2)) ^ 2 -
          (3 / 2 : ℝ) * c) := mul_nonneg (sq_nonneg lam) (by linarith)
    have ht3 : 0 ≤ lam ^ 2 * (1 / 9 : ℝ) * c ^ 6 := by positivity
    linarith
  nlinarith [norm_nonneg ((1 : ℂ) - (lam : ℂ) * fvSymbol4 θ)]

/-- Exact forward-Euler critical CFL = 0 for `Φ⁴`. -/
theorem fvFlux4_euler_cfl_iff (lam : ℝ) :
    (∀ θ : ℝ, ‖(1 : ℂ) - (lam : ℂ) * fvSymbol4 θ‖ ≤ 1) ↔ lam = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, by rintro rfl θ; simp⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hre : ((1 : ℂ) - (lam : ℂ) * fvSymbol4 Real.pi).re = 1 - 8 / 3 * lam := by
      rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, fvSymbol4_re,
        Real.cos_two_mul, Real.cos_three_mul, Real.cos_pi]; ring
    have him : ((1 : ℂ) - (lam : ℂ) * fvSymbol4 Real.pi).im = 0 := by
      rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, fvSymbol4_im,
        Real.sin_two_mul, Real.sin_three_mul, Real.sin_pi]; ring
    have hn : ‖(1 : ℂ) - (lam : ℂ) * fvSymbol4 Real.pi‖ ^ 2 ≤ 1 := by
      nlinarith [h Real.pi, norm_nonneg ((1 : ℂ) - (lam : ℂ) * fvSymbol4 Real.pi)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him] at hn
    nlinarith
  · obtain ⟨θ, hθ⟩ := fvFlux4_euler_unstable hgt; linarith [h θ]

end VonNeumannStability

/-! ### 4. Boundary Reconstruction, Diffusive Extrapolation, Remark 3, and Table 2 -/

section BoundaryConditions

/-- Jin--Xin reduced-moment boundary vector `[u_b; v_{1,b}; ...; v_{d,b}]` with
`v_{i_perp, b} = v_perp_b` and `v_{i,b} = 0` for `i ≠ i_perp`. -/
noncomputable def boundaryJinXinVar {d p : ℕ} (u_b : Fin p → ℝ) (i_perp : Fin d)
    (v_perp_b : Fin p → ℝ) : ReducedMomentRow d p → ℝ :=
  Sum.elim u_b fun ⟨i, r⟩ ↦ if i = i_perp then v_perp_b r else 0

lemma boundaryJinXinVar_def {d p : ℕ} (u_b : Fin p → ℝ) (i_perp : Fin d)
    (v_perp_b : Fin p → ℝ) :
    boundaryJinXinVar u_b i_perp v_perp_b =
      Sum.elim u_b fun ⟨i, r⟩ ↦ if i = i_perp then v_perp_b r else 0 := by rfl

@[simp, grind =]
lemma boundaryJinXinVar_apply_inl {d p : ℕ} (u_b : Fin p → ℝ) (i_perp : Fin d)
    (v_perp_b : Fin p → ℝ) (r : Fin p) :
    boundaryJinXinVar u_b i_perp v_perp_b (Sum.inl r) = u_b r := by rfl

@[simp, grind =]
lemma boundaryJinXinVar_apply_inr {d p : ℕ} (u_b : Fin p → ℝ) (i_perp : Fin d)
    (v_perp_b : Fin p → ℝ) (i : Fin d) (r : Fin p) :
    boundaryJinXinVar u_b i_perp v_perp_b (Sum.inr (i, r)) =
      if i = i_perp then v_perp_b r else 0 := by rfl

/-- Boundary distribution reconstruction `F_b = Q̄⁺ [u_b; v_{1,b}; ...; v_{d,b}]`. -/
noncomputable def boundaryDist {d k p : ℕ}
    (Qbar_plus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (u_b : Fin p → ℝ) (i_perp : Fin d) (v_perp_b : Fin p → ℝ) : Fin k × Fin p → ℝ :=
  Qbar_plus *ᵥ boundaryJinXinVar u_b i_perp v_perp_b

lemma boundaryDist_def {d k p : ℕ}
    (Qbar_plus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (u_b : Fin p → ℝ) (i_perp : Fin d) (v_perp_b : Fin p → ℝ) :
    boundaryDist Qbar_plus u_b i_perp v_perp_b =
      Qbar_plus *ᵥ boundaryJinXinVar u_b i_perp v_perp_b := by rfl

@[simp, grind =]
lemma boundaryDist_apply {d k p : ℕ}
    (Qbar_plus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (u_b : Fin p → ℝ) (i_perp : Fin d) (v_perp_b : Fin p → ℝ) (wr : Fin k × Fin p) :
    boundaryDist Qbar_plus u_b i_perp v_perp_b wr =
      (Qbar_plus *ᵥ boundaryJinXinVar u_b i_perp v_perp_b) wr := by rfl

/-- Exact reduced-moment reconstruction for `boundaryDist` under any right inverse `Q̄ Q̄⁺ = I`. -/
theorem reducedMomentsMatrix_mulVec_boundaryDist {d k p : ℕ} {vel : Fin d → Fin k → ℝ}
    {Qbar_plus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ}
    (hInv : reducedMomentsMatrix p vel * Qbar_plus = 1)
    (u_b : Fin p → ℝ) (i_perp : Fin d) (v_perp_b : Fin p → ℝ) :
    reducedMomentsMatrix p vel *ᵥ boundaryDist Qbar_plus u_b i_perp v_perp_b =
      boundaryJinXinVar u_b i_perp v_perp_b := by
  rw [boundaryDist_def, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

/-- Boundary macroscopic consistency `ℙ F_b = u_b`. -/
theorem kineticProjector_mulVec_boundaryDist {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (u_b : Fin p → ℝ) (i_perp : Fin d) (v_perp_b : Fin p → ℝ) :
    kineticProjector k p *ᵥ
        boundaryDist (reducedMomentsPinv hk (momentsMatrix vel H)) u_b i_perp v_perp_b =
      u_b := by
  have hred := reducedMomentsMatrix_mulVec_boundaryDist
    (reducedMomentsMatrix_mul_reducedMomentsPinv hk hQ) u_b i_perp v_perp_b
  ext r; simpa [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct] using congrFun hred (Sum.inl r)

/-- Normal flux consistency `ℙ Λ_{i_perp} F_b = v_perp_b`. -/
theorem kineticProjector_mulVec_vel_boundaryDist_self {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (u_b : Fin p → ℝ) (i_perp : Fin d) (v_perp_b : Fin p → ℝ) :
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i_perp) *ᵥ
        boundaryDist (reducedMomentsPinv hk (momentsMatrix vel H)) u_b i_perp v_perp_b) =
      v_perp_b := by
  have hred := reducedMomentsMatrix_mulVec_boundaryDist
    (reducedMomentsMatrix_mul_reducedMomentsPinv hk hQ) u_b i_perp v_perp_b
  ext r; rw [← firstOrderBlock_mulVec]
  simpa [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct] using
    congrFun hred (Sum.inr (i_perp, r))

/-- Tangential flux vanishing `ℙ Λ_i F_b = 0` for `i ≠ i_perp`. -/
theorem kineticProjector_mulVec_vel_boundaryDist_of_ne {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (u_b : Fin p → ℝ) {i i_perp : Fin d} (hi : i ≠ i_perp) (v_perp_b : Fin p → ℝ) :
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ
        boundaryDist (reducedMomentsPinv hk (momentsMatrix vel H)) u_b i_perp v_perp_b) =
      0 := by
  have hred := reducedMomentsMatrix_mulVec_boundaryDist
    (reducedMomentsMatrix_mul_reducedMomentsPinv hk hQ) u_b i_perp v_perp_b
  ext r; rw [← firstOrderBlock_mulVec]
  simpa [reducedMomentsMatrix_def, Matrix.mulVec, dotProduct, hi] using
    congrFun hred (Sum.inr (i, r))

/-- Regularized boundary distribution annihilates high-order moments: `ℍ F_b = 0`. -/
theorem highMoment_mulVec_boundaryDist {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (u_b : Fin p → ℝ) (i_perp : Fin d) (v_perp_b : Fin p → ℝ) :
    H *ᵥ boundaryDist (reducedMomentsPinv hk (momentsMatrix vel H)) u_b i_perp v_perp_b = 0 := by
  rw [boundaryDist_def, Matrix.mulVec_mulVec, highMoment_mul_reducedMomentsPinv hk hQ,
    Matrix.zero_mulVec]

/-- Cell diffusive flux `d_{⊥,j} = ℙ Λ_⊥ F_j - f_⊥(ℙ F_j)`. -/
noncomputable def diffusiveFluxAt {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (f_perp : (Fin p → ℝ) → (Fin p → ℝ)) (i_perp : Fin d) (F_j : Fin k × Fin p → ℝ) :
    Fin p → ℝ :=
  kineticProjector k p *ᵥ (kineticVelMatrix p (vel i_perp) *ᵥ F_j) -
    f_perp (kineticProjector k p *ᵥ F_j)

lemma diffusiveFluxAt_def {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (f_perp : (Fin p → ℝ) → (Fin p → ℝ)) (i_perp : Fin d) (F_j : Fin k × Fin p → ℝ) :
    diffusiveFluxAt vel f_perp i_perp F_j =
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i_perp) *ᵥ F_j) -
        f_perp (kineticProjector k p *ᵥ F_j) := by rfl

@[simp, grind =]
lemma diffusiveFluxAt_apply {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (f_perp : (Fin p → ℝ) → (Fin p → ℝ)) (i_perp : Fin d) (F_j : Fin k × Fin p → ℝ)
    (r : Fin p) :
    diffusiveFluxAt vel f_perp i_perp F_j r =
      (kineticProjector k p *ᵥ (kineticVelMatrix p (vel i_perp) *ᵥ F_j) -
        f_perp (kineticProjector k p *ᵥ F_j)) r := by rfl

/-- Second-order extrapolated boundary diffusive flux `d_{⊥,b} = (3/2) d_{⊥,1} - (1/2) d_{⊥,2}`. -/
noncomputable def boundaryDiffFluxExtrap {p : ℕ} (d1 d2 : Fin p → ℝ) : Fin p → ℝ :=
  (3 / 2 : ℝ) • d1 - (1 / 2 : ℝ) • d2

lemma boundaryDiffFluxExtrap_def {p : ℕ} (d1 d2 : Fin p → ℝ) :
    boundaryDiffFluxExtrap d1 d2 = (3 / 2 : ℝ) • d1 - (1 / 2 : ℝ) • d2 := by rfl

@[simp, grind =]
lemma boundaryDiffFluxExtrap_apply {p : ℕ} (d1 d2 : Fin p → ℝ) (r : Fin p) :
    boundaryDiffFluxExtrap d1 d2 r = 3 / 2 * d1 r - d2 r / 2 := by
  simp [boundaryDiffFluxExtrap_def]; ring

/-- Boundary normal total flux `v_{⊥,b}^ε = f_⊥(u_b) + d_{⊥,b}`. -/
noncomputable def boundaryNormalFlux {p : ℕ} (f_perp : (Fin p → ℝ) → (Fin p → ℝ))
    (u_b d_perp_b : Fin p → ℝ) : Fin p → ℝ :=
  f_perp u_b + d_perp_b

lemma boundaryNormalFlux_def {p : ℕ} (f_perp : (Fin p → ℝ) → (Fin p → ℝ))
    (u_b d_perp_b : Fin p → ℝ) :
    boundaryNormalFlux f_perp u_b d_perp_b = f_perp u_b + d_perp_b := by rfl

@[simp, grind =]
lemma boundaryNormalFlux_apply {p : ℕ} (f_perp : (Fin p → ℝ) → (Fin p → ℝ))
    (u_b d_perp_b : Fin p → ℝ) (r : Fin p) :
    boundaryNormalFlux f_perp u_b d_perp_b r = f_perp u_b r + d_perp_b r := by rfl

/-- Boundary kinetic flux `Φ_b = Λ_⊥ F_b`. -/
noncomputable def boundaryFlux {d k p : ℕ} (vel : Fin d → Fin k → ℝ) (i_perp : Fin d)
    (F_b : Fin k × Fin p → ℝ) : Fin k × Fin p → ℝ :=
  kineticVelMatrix p (vel i_perp) *ᵥ F_b

lemma boundaryFlux_def {d k p : ℕ} (vel : Fin d → Fin k → ℝ) (i_perp : Fin d)
    (F_b : Fin k × Fin p → ℝ) :
    boundaryFlux vel i_perp F_b = kineticVelMatrix p (vel i_perp) *ᵥ F_b := by rfl

@[simp, grind =]
lemma boundaryFlux_apply {d k p : ℕ} (vel : Fin d → Fin k → ℝ) (i_perp : Fin d)
    (F_b : Fin k × Fin p → ℝ) (w : Fin k) (r : Fin p) :
    boundaryFlux vel i_perp F_b (w, r) = vel i_perp w * F_b (w, r) := by
  simp [boundaryFlux_def]

/-- Exactness of `boundaryDiffFluxExtrap` on affine functions at `x_b + h/2` and `x_b + 3h/2`. -/
theorem boundaryDiffFluxExtrap_affine {p : ℕ} (c₀ c₁ : Fin p → ℝ) (h : ℝ) :
    boundaryDiffFluxExtrap (c₀ + (h / 2) • c₁) (c₀ + (3 * h / 2) • c₁) = c₀ := by
  ext r; simp only [boundaryDiffFluxExtrap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Second-order consistency of `boundaryDiffFluxExtrap` for `C²` functions at cell centers. -/
theorem boundaryDiffFluxExtrap_isBigO {p : ℕ} (x_b : ℝ) {d : ℝ → Fin p → ℝ}
    (hd : ContDiff ℝ 2 d) :
    (fun h : ℝ ↦
      boundaryDiffFluxExtrap (d (x_b + h / 2)) (d (x_b + 3 * h / 2)) - d x_b) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 2 := by
  have h1 := (taylor_shift_isBigO hd x_b (1 / 2)).const_smul_left (3 / 2 : ℝ)
  have h2 := (taylor_shift_isBigO hd x_b (3 / 2)).const_smul_left (1 / 2 : ℝ)
  convert h1.sub h2 using 1
  ext h r
  simp only [boundaryDiffFluxExtrap_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, pow_zero, pow_one, mul_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    show x_b + 1 / 2 * h = x_b + h / 2 by ring,
    show x_b + 3 / 2 * h = x_b + 3 * h / 2 by ring]
  ring

/-- Consistency of the projected boundary kinetic flux `ℙ Φ_b = f_⊥(u_b) + d_{⊥,b}`. -/
theorem kineticProjector_mulVec_boundaryFlux_eq {d h k p : ℕ} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (f_perp : (Fin p → ℝ) → (Fin p → ℝ)) (u_b d1 d2 : Fin p → ℝ) (i_perp : Fin d) :
    let F_b := boundaryDist (reducedMomentsPinv hk (momentsMatrix vel H)) u_b i_perp
      (boundaryNormalFlux f_perp u_b (boundaryDiffFluxExtrap d1 d2))
    kineticProjector k p *ᵥ boundaryFlux vel i_perp F_b =
      boundaryNormalFlux f_perp u_b (boundaryDiffFluxExtrap d1 d2) := by
  intro F_b; rw [boundaryFlux_def]
  exact kineticProjector_mulVec_vel_boundaryDist_self hk hQ u_b i_perp _

/-- Row `0` (mass conservation) of the 2D Navier--Stokes diffusion tensor vanishes identically. -/
theorem nsDiff_row_zero (μ lam γ Pr : ℝ) (u : Fin 4 → ℝ) (i j : Fin 2) (c : Fin 4) :
    nsDiff μ lam γ Pr u i j 0 c = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases c <;> simp [nsDiff_def]

/-- Mass component of `nsDiff *ᵥ v` vanishes identically. -/
theorem nsDiff_mulVec_zero (μ lam γ Pr : ℝ) (u : Fin 4 → ℝ) (i j : Fin 2) (v : Fin 4 → ℝ) :
    (nsDiff μ lam γ Pr u i j *ᵥ v) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct, nsDiff_row_zero]

/-- Mass component of the Navier--Stokes diffusive flux `-∑_j D_{ij} ∂_{x_j} u` vanishes. -/
theorem nsSystem_diffFlux_zero (γ μ lam Pr : ℝ) (u : Fin 4 → ℝ) (u_x : Fin 2 → Fin 4 → ℝ)
    (i : Fin 2) :
    (∑ j : Fin 2, (nsSystem γ μ lam Pr).diff u i j *ᵥ u_x j) 0 = 0 := by
  simp [nsSystem_def, Finset.sum_apply, nsDiff_mulVec_zero]

/-- Extrapolating zero mass-diffusion fluxes yields zero boundary diffusive mass flux. -/
theorem boundaryDiffFluxExtrap_zero_of_zero {p : ℕ} {d1 d2 : Fin p → ℝ} {r : Fin p}
    (h1 : d1 r = 0) (h2 : d2 r = 0) :
    boundaryDiffFluxExtrap d1 d2 r = 0 := by
  simp [boundaryDiffFluxExtrap_apply, h1, h2]

/-- For Navier--Stokes boundary data with vanishing diffusive mass components `d_{⊥,1} 0 = 0` and
`d_{⊥,2} 0 = 0`, the boundary mass flux reduces to `nsFlux γ i_perp u_b 0` and vanishes at any
stationary (zero normal momentum) wall. -/
theorem ns_boundaryFlux_mass_conservation {h k : ℕ} (hk : 1 + 2 + h = k)
    {vel : Fin 2 → Fin k → ℝ} {H : Matrix (Fin h × Fin 4) (Fin k × Fin 4) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (γ : ℝ) (i_perp : Fin 2) (u_b d1 d2 : Fin 4 → ℝ)
    (hd1 : d1 0 = 0) (hd2 : d2 0 = 0) :
    let F_b := boundaryDist (reducedMomentsPinv hk (momentsMatrix vel H)) u_b i_perp
      (boundaryNormalFlux (nsFlux γ i_perp) u_b (boundaryDiffFluxExtrap d1 d2))
    (kineticProjector k 4 *ᵥ boundaryFlux vel i_perp F_b) 0 = nsFlux γ i_perp u_b 0 ∧
      (u_b (if i_perp = 0 then 1 else 2) = 0 →
        (kineticProjector k 4 *ᵥ boundaryFlux vel i_perp F_b) 0 = 0) := by
  intro F_b
  have hflux := congrFun (kineticProjector_mulVec_boundaryFlux_eq hk hQ (nsFlux γ i_perp)
    u_b d1 d2 i_perp) 0
  have hmass : (kineticProjector k 4 *ᵥ boundaryFlux vel i_perp F_b) 0 =
      nsFlux γ i_perp u_b 0 := by
    rw [hflux, boundaryNormalFlux_apply, boundaryDiffFluxExtrap_zero_of_zero hd1 hd2, add_zero]
  refine ⟨hmass, fun hu ↦ ?_⟩
  rw [hmass]; fin_cases i_perp <;> simpa [nsFlux_def] using hu

/-- Boundary second-order flux `Φ^{2,*}_{1+1/2} = a (F_1 + (1/3)(F_2 - F_b))`. -/
noncomputable def fvFlux2Boundary (a F_b F_1 F_2 : ℝ) : ℝ :=
  a * (F_1 + (1 / 3 : ℝ) * (F_2 - F_b))

lemma fvFlux2Boundary_def (a F_b F_1 F_2 : ℝ) :
    fvFlux2Boundary a F_b F_1 F_2 = a * (F_1 + (1 / 3 : ℝ) * (F_2 - F_b)) := by rfl

@[simp, grind =]
lemma fvFlux2Boundary_apply (a F_b F_1 F_2 : ℝ) :
    fvFlux2Boundary a F_b F_1 F_2 = a * (F_1 + (F_2 - F_b) / 3) := by
  simp only [fvFlux2Boundary_def]; ring

theorem fvFlux2Boundary_zero_vel (F_b F_1 F_2 : ℝ) :
    fvFlux2Boundary 0 F_b F_1 F_2 = 0 := by simp

/-- Exactness of `fvFlux2Boundary` on quadratic polynomials at interface `x_b + h` and for the
cell-1 finite-volume derivative at `x_b + h / 2`. -/
theorem fvFlux2Boundary_poly (a x_b h : ℝ) {P : Polynomial ℝ} (hP : P.natDegree ≤ 2) :
    fvFlux2Boundary a (P.eval x_b) (P.eval (x_b + h / 2)) (P.eval (x_b + 3 * h / 2)) =
        a * P.eval (x_b + h) ∧
      (h ≠ 0 →
        (fvFlux2Boundary a (P.eval x_b) (P.eval (x_b + h / 2)) (P.eval (x_b + 3 * h / 2)) -
          a * P.eval x_b) / h = a * P.derivative.eval (x_b + h / 2)) := by
  have hev : ∀ y : ℝ, P.eval y = P.coeff 0 + P.coeff 1 * y + P.coeff 2 * y ^ 2 := fun y ↦ by
    rw [poly_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hdev : P.derivative.eval (x_b + h / 2) =
      P.coeff 1 + 2 * P.coeff 2 * (x_b + h / 2) := by
    rw [poly_deriv_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_one]; ring
  refine ⟨by simp only [fvFlux2Boundary_def, hev]; ring, fun hh ↦ ?_⟩
  simp only [fvFlux2Boundary_def, hev, hdev]; field_simp; ring

/-- Third-order accuracy of `Φ^{2,*}` at interface `x_{1+1/2} = x_b + h`. -/
theorem fvFlux2Boundary_interface_isBigO (a x_b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    (fun h : ℝ ↦
      fvFlux2Boundary a (f x_b) (f (x_b + h / 2)) (f (x_b + 3 * h / 2)) - a * f (x_b + h)) =O[
      𝓝 0] fun h ↦ h ^ 3 := by
  have hb := (taylor_shift_isBigO hf x_b 0).const_mul_left (-(1 / 3 : ℝ) * a)
  have h1 := (taylor_shift_isBigO hf x_b (1 / 2)).const_mul_left a
  have h2 := (taylor_shift_isBigO hf x_b (3 / 2)).const_mul_left ((1 / 3 : ℝ) * a)
  have hi := (taylor_shift_isBigO hf x_b 1).const_mul_left a
  convert ((h1.add h2).add hb).sub hi using 1
  ext h
  simp only [fvFlux2Boundary_def, Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, pow_zero, pow_one, mul_one, mul_zero, zero_mul, add_zero, one_mul, smul_eq_mul,
    show x_b + 1 / 2 * h = x_b + h / 2 by ring,
    show x_b + 3 / 2 * h = x_b + 3 * h / 2 by ring]
  ring

/-- Second-order cell-1 derivative accuracy of `(Φ^{2,*}_{1+1/2} - Φ_b) / h` at
`x_1 = x_b + h/2`. -/
theorem fvFlux2Boundary_deriv_isBigO (a x_b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    (fun h : ℝ ↦
      (fvFlux2Boundary a (f x_b) (f (x_b + h / 2)) (f (x_b + 3 * h / 2)) - a * f x_b) / h -
        a * deriv f (x_b + h / 2)) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
  have hb := (taylor_shift_isBigO hf x_b 0).const_mul_left (-(4 / 3 : ℝ) * a)
  have h1 := (taylor_shift_isBigO hf x_b (1 / 2)).const_mul_left a
  have h2 := (taylor_shift_isBigO hf x_b (3 / 2)).const_mul_left ((1 / 3 : ℝ) * a)
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf |>.2.2
  have hd := (taylor_shift_isBigO hf' x_b (1 / 2)).const_mul_left a
  have hhd : (fun h : ℝ ↦ h * (a * (deriv f (x_b + (1 / 2 : ℝ) * h) -
      ∑ m ∈ Finset.range 2, ((Nat.factorial m : ℝ)⁻¹ * (1 / 2 : ℝ) ^ m * h ^ m) •
        iteratedDeriv m (deriv f) x_b))) =O[𝓝 0] fun h ↦ h ^ 3 := by
    convert ((isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).mul hd) using 1
    ext h; ring
  have hnum : (fun h : ℝ ↦
      (fvFlux2Boundary a (f x_b) (f (x_b + h / 2)) (f (x_b + 3 * h / 2)) - a * f x_b) -
        a * h * deriv f (x_b + h / 2)) =O[𝓝 0] fun h ↦ h ^ 3 := by
    convert ((h1.add h2).add hb).sub hhd using 1
    ext h
    simp only [fvFlux2Boundary_def, Finset.sum_range_succ, iteratedDeriv_zero,
      iteratedDeriv_succ, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, mul_zero, zero_mul,
      add_zero, smul_eq_mul,
      show x_b + 1 / 2 * h = x_b + h / 2 by ring,
      show x_b + 3 / 2 * h = x_b + 3 * h / 2 by ring]
    ring
  exact (isBigO_real_div_self_nhdsNE (m := 2) hnum).congr'
    (by filter_upwards [self_mem_nhdsWithin] with h hh
        have hh0 : h ≠ 0 := hh; field_simp [hh0])
    EventuallyEq.rfl

/-- Spatial discretization order near a boundary. -/
inductive BoundaryOrder
  /-- First-order upwind discretization `δ_x^1`. -/
  | order1
  /-- Second-order discretization `δ_x^2` with `Φ^{2,*}` at `x_{1+1/2}`. -/
  | order2
  /-- Fourth-order discretization `δ_x^4` with `Φ^{2,*}`/`Φ²` transition near the boundary. -/
  | order4
  deriving DecidableEq, Repr

/-- First three interior cell interfaces near a left boundary. -/
inductive BoundaryInterface
  /-- Interface `x_{1+1/2}` between cells 1 and 2. -/
  | i12
  /-- Interface `x_{2+1/2}` between cells 2 and 3. -/
  | i23
  /-- Interface `x_{3+1/2}` between cells 3 and 4. -/
  | i34
  deriving DecidableEq, Repr

/-- Boundary interface flux selection near a left boundary wall. -/
noncomputable def boundaryInterfaceFlux (ord : BoundaryOrder) (iface : BoundaryInterface)
    (a F_b : ℝ) (F : ℤ → ℝ) : ℝ :=
  match ord, iface with
  | .order1, .i12 => fvFlux1 a F 1
  | .order1, .i23 => fvFlux1 a F 2
  | .order1, .i34 => fvFlux1 a F 3
  | .order2, .i12 => if 0 < a then fvFlux2Boundary a F_b (F 1) (F 2) else fvFlux2 a F 1
  | .order2, .i23 => fvFlux2 a F 2
  | .order2, .i34 => fvFlux2 a F 3
  | .order4, .i12 => if 0 < a then fvFlux2Boundary a F_b (F 1) (F 2) else fvFlux4 a F 1
  | .order4, .i23 => if 0 < a then fvFlux2 a F 2 else fvFlux4 a F 2
  | .order4, .i34 => fvFlux4 a F 3

lemma boundaryInterfaceFlux_def (ord : BoundaryOrder) (iface : BoundaryInterface)
    (a F_b : ℝ) (F : ℤ → ℝ) :
    boundaryInterfaceFlux ord iface a F_b F =
      match ord, iface with
      | .order1, .i12 => fvFlux1 a F 1
      | .order1, .i23 => fvFlux1 a F 2
      | .order1, .i34 => fvFlux1 a F 3
      | .order2, .i12 => if 0 < a then fvFlux2Boundary a F_b (F 1) (F 2) else fvFlux2 a F 1
      | .order2, .i23 => fvFlux2 a F 2
      | .order2, .i34 => fvFlux2 a F 3
      | .order4, .i12 => if 0 < a then fvFlux2Boundary a F_b (F 1) (F 2) else fvFlux4 a F 1
      | .order4, .i23 => if 0 < a then fvFlux2 a F 2 else fvFlux4 a F 2
      | .order4, .i34 => fvFlux4 a F 3 := by rfl

@[simp]
theorem boundaryInterfaceFlux_zero_vel (ord : BoundaryOrder) (iface : BoundaryInterface)
    (F_b : ℝ) (F : ℤ → ℝ) :
    boundaryInterfaceFlux ord iface 0 F_b F = 0 := by
  cases ord <;> cases iface <;> simp [boundaryInterfaceFlux_def]

/-- Boundary interface flux formulas for first-order space discretization. -/
@[simp, grind =]
theorem boundaryInterfaceFlux_order1 (iface : BoundaryInterface) (a F_b : ℝ) (F : ℤ → ℝ) :
    boundaryInterfaceFlux .order1 iface a F_b F =
      match iface with
      | .i12 => fvFlux1 a F 1
      | .i23 => fvFlux1 a F 2
      | .i34 => fvFlux1 a F 3 := by
  cases iface <;> rfl

/-- Boundary interface flux formulas for second-order space discretization (`a > 0`). -/
theorem boundaryInterfaceFlux_order2_pos (iface : BoundaryInterface) {a : ℝ} (ha : 0 < a)
    (F_b : ℝ) (F : ℤ → ℝ) :
    boundaryInterfaceFlux .order2 iface a F_b F =
      match iface with
      | .i12 => fvFlux2Boundary a F_b (F 1) (F 2)
      | .i23 => fvFlux2 a F 2
      | .i34 => fvFlux2 a F 3 := by
  cases iface <;> simp [boundaryInterfaceFlux_def, ha]

/-- Boundary interface flux formulas for second-order space discretization (`a < 0`). -/
theorem boundaryInterfaceFlux_order2_neg (iface : BoundaryInterface) {a : ℝ} (ha : a < 0)
    (F_b : ℝ) (F : ℤ → ℝ) :
    boundaryInterfaceFlux .order2 iface a F_b F =
      match iface with
      | .i12 => fvFlux2 a F 1
      | .i23 => fvFlux2 a F 2
      | .i34 => fvFlux2 a F 3 := by
  cases iface <;> simp [boundaryInterfaceFlux_def, ha.not_gt]

/-- Boundary interface flux formulas for fourth-order space discretization (`a > 0`). -/
theorem boundaryInterfaceFlux_order4_pos (iface : BoundaryInterface) {a : ℝ} (ha : 0 < a)
    (F_b : ℝ) (F : ℤ → ℝ) :
    boundaryInterfaceFlux .order4 iface a F_b F =
      match iface with
      | .i12 => fvFlux2Boundary a F_b (F 1) (F 2)
      | .i23 => fvFlux2 a F 2
      | .i34 => fvFlux4 a F 3 := by
  cases iface <;> simp [boundaryInterfaceFlux_def, ha]

/-- Boundary interface flux formulas for fourth-order space discretization (`a < 0`). -/
theorem boundaryInterfaceFlux_order4_neg (iface : BoundaryInterface) {a : ℝ} (ha : a < 0)
    (F_b : ℝ) (F : ℤ → ℝ) :
    boundaryInterfaceFlux .order4 iface a F_b F =
      match iface with
      | .i12 => fvFlux4 a F 1
      | .i23 => fvFlux4 a F 2
      | .i34 => fvFlux4 a F 3 := by
  cases iface <;> simp [boundaryInterfaceFlux_def, ha.not_gt]

/-- Interior-stencil admissibility: every cell index accessed by `boundaryInterfaceFlux` is `≥ 1`
(plus `F_b` for `Φ^{2,*}`), so values at `k ≤ 0` are unused. -/
theorem boundaryInterfaceFlux_interior_congr (ord : BoundaryOrder) (iface : BoundaryInterface)
    (a F_b : ℝ) {F G : ℤ → ℝ} (hFG : ∀ k : ℤ, 1 ≤ k → F k = G k) :
    boundaryInterfaceFlux ord iface a F_b F = boundaryInterfaceFlux ord iface a F_b G := by
  have h1 : F 1 = G 1 := hFG 1 (by omega)
  have h2 : F 2 = G 2 := hFG 2 (by omega)
  have h3 : F 3 = G 3 := hFG 3 (by omega)
  have h4 : F 4 = G 4 := hFG 4 (by omega)
  have h5 : F 5 = G 5 := hFG 5 (by omega)
  have h6 : F 6 = G 6 := hFG 6 (by omega)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · cases ord <;> cases iface <;>
      simp only [boundaryInterfaceFlux_def, fvFlux1_def, fvFlux2_def, fvFlux4_def,
        ha.not_ge, ha.not_gt, ite_false, Int.reduceAdd, h1, h2, h3, h4, h5, h6]
  · simp
  · cases ord <;> cases iface <;>
      simp only [boundaryInterfaceFlux_def, fvFlux1_def, fvFlux2_def, fvFlux4_def,
        fvFlux2Boundary_def, ha, ha.le, ite_true, Int.reduceAdd, Int.reduceSub, h1, h2, h3, h4]

/-- Exactness of all boundary interface fluxes on constant states `F_k = c (k ≥ 1), F_b = c`. -/
theorem boundaryInterfaceFlux_const (ord : BoundaryOrder) (iface : BoundaryInterface)
    (a c : ℝ) {F : ℤ → ℝ} (hFc : ∀ k : ℤ, 1 ≤ k → F k = c) :
    boundaryInterfaceFlux ord iface a c F = a * c := by
  have h1 : F 1 = c := hFc 1 (by omega)
  have h2 : F 2 = c := hFc 2 (by omega)
  have h3 : F 3 = c := hFc 3 (by omega)
  have h4 : F 4 = c := hFc 4 (by omega)
  have h5 : F 5 = c := hFc 5 (by omega)
  have h6 : F 6 = c := hFc 6 (by omega)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · cases ord <;> cases iface <;>
      simp only [boundaryInterfaceFlux_def, fvFlux1_def, fvFlux2_def, fvFlux4_def,
        ha.not_ge, ha.not_gt, ite_false, Int.reduceAdd, h1, h2, h3, h4, h5, h6] <;> ring
  · simp
  · cases ord <;> cases iface <;>
      simp only [boundaryInterfaceFlux_def, fvFlux1_def, fvFlux2_def, fvFlux4_def,
        fvFlux2Boundary_def, ha, ha.le, ite_true, Int.reduceAdd, Int.reduceSub,
        h1, h2, h3, h4] <;> ring

end BoundaryConditions

/-! ### 5. Second-Order Neumann Boundary Extrapolation (Section 5.2) and Non-Vacuity -/

section NeumannBC

/-- Second-order zero normal-derivative boundary extrapolation `q_b = (9/8) q_1 - (1/8) q_2`
used for wall pressure and adiabatic wall temperature. -/
noncomputable def neumannZeroGradExtrap (f1 f2 : ℝ) : ℝ :=
  (9 / 8 : ℝ) * f1 - (1 / 8 : ℝ) * f2

lemma neumannZeroGradExtrap_def (f1 f2 : ℝ) :
    neumannZeroGradExtrap f1 f2 = (9 / 8 : ℝ) * f1 - (1 / 8 : ℝ) * f2 := by rfl

@[simp, grind =]
lemma neumannZeroGradExtrap_apply (f1 f2 : ℝ) :
    neumannZeroGradExtrap f1 f2 = 9 / 8 * f1 - f2 / 8 := by
  simp only [neumannZeroGradExtrap_def]; ring

/-- Exactness of `neumannZeroGradExtrap` on pure quadratic profiles `c₀ + c₂ (x - x_b)^2`. -/
theorem neumannZeroGradExtrap_exact_quad (c₀ c₂ x_b h : ℝ) :
    neumannZeroGradExtrap (c₀ + c₂ * (x_b + h / 2 - x_b) ^ 2)
      (c₀ + c₂ * (x_b + 3 * h / 2 - x_b) ^ 2) = c₀ := by
  simp only [neumannZeroGradExtrap_def]; ring

/-- Exactness of `neumannZeroGradExtrap` on any quadratic polynomial with `P'(x_b) = 0`. -/
theorem neumannZeroGradExtrap_exact_poly (x_b h : ℝ) {P : Polynomial ℝ} (hP : P.natDegree ≤ 2)
    (hderiv : P.derivative.eval x_b = 0) :
    neumannZeroGradExtrap (P.eval (x_b + h / 2)) (P.eval (x_b + 3 * h / 2)) = P.eval x_b := by
  have hev : ∀ y : ℝ, P.eval y = P.coeff 0 + P.coeff 1 * y + P.coeff 2 * y ^ 2 := fun y ↦ by
    rw [poly_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hdev : P.coeff 1 + 2 * P.coeff 2 * x_b = 0 := by
    rw [poly_deriv_eval_sum hP, Finset.sum_range_succ, Finset.sum_range_one] at hderiv
    norm_num at hderiv; linarith
  have hc1 : P.coeff 1 = -2 * P.coeff 2 * x_b := by linarith
  simp only [neumannZeroGradExtrap_def, hev, hc1]; ring

/-- Taylor expansion of `9/8 f(x_b + h/2) - 1/8 f(x_b + 3h/2)` to third order. -/
theorem neumannZeroGradExtrap_taylor_isBigO (x_b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    (fun h : ℝ ↦ neumannZeroGradExtrap (f (x_b + h / 2)) (f (x_b + 3 * h / 2)) - f x_b -
      (3 / 8 : ℝ) * h * deriv f x_b) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have h1 := (taylor_shift_isBigO hf x_b (1 / 2)).const_mul_left (9 / 8 : ℝ)
  have h2 := (taylor_shift_isBigO hf x_b (3 / 2)).const_mul_left (1 / 8 : ℝ)
  convert h1.sub h2 using 1
  ext h
  simp only [neumannZeroGradExtrap_def, Finset.sum_range_succ, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, smul_eq_mul,
    show x_b + 1 / 2 * h = x_b + h / 2 by ring,
    show x_b + 3 / 2 * h = x_b + 3 * h / 2 by ring]
  ring

/-- Third-order boundary accuracy of `neumannZeroGradExtrap` whenever `f'(x_b) = 0`. -/
theorem neumannZeroGradExtrap_zero_deriv_isBigO (x_b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hderiv : deriv f x_b = 0) :
    (fun h : ℝ ↦ neumannZeroGradExtrap (f (x_b + h / 2)) (f (x_b + 3 * h / 2)) - f x_b) =O[
      𝓝 0] fun h ↦ h ^ 3 := by
  simpa [hderiv] using neumannZeroGradExtrap_taylor_isBigO x_b hf

/-- Second-order normal-derivative consistency of `(9/8 f_1 - 1/8 f_2 - f_b) / (3h/8)`. -/
theorem neumannZeroGradExtrap_deriv_isBigO (x_b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    (fun h : ℝ ↦
      (neumannZeroGradExtrap (f (x_b + h / 2)) (f (x_b + 3 * h / 2)) - f x_b) /
        ((3 / 8 : ℝ) * h) - deriv f x_b) =O[𝓝[≠] 0] fun h ↦ h ^ 2 := by
  have hdiv := (isBigO_real_div_self_nhdsNE (m := 2)
    (neumannZeroGradExtrap_taylor_isBigO x_b hf)).const_mul_left (8 / 3 : ℝ)
  refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh; field_simp [hh0]

/-- Joint non-vacuity witness: 4-wave D2Q4 velocities with stationary-wall 2D Navier--Stokes
state `u_b = ![1, 0, 0, 3]` give invertible `Q`, `ℙ F_b = u_b`, `ℍ F_b = 0`, and exact vanishing
boundary mass flux `(ℙ Φ_b) 0 = 0`. -/
theorem spaceAndBoundary_nonvacuous :
    let vel : Fin 2 → Fin 4 → ℝ := fun i ↦ match i.val with
      | 0 => ![-5, 5, 0, 0]
      | _ => ![0, 0, -5, 5]
    let H : Matrix (Fin 1 × Fin 4) (Fin 4 × Fin 4) ℝ :=
      Matrix.of fun ⟨_, r⟩ ⟨w, c⟩ ↦
        if r = c then (if w.val < 2 then 1 else -1) else 0
    let u_b : Fin 4 → ℝ := ![1, 0, 0, 3]
    let d1 : Fin 4 → ℝ := ![0, 1 / 10, 0, 0]
    let d2 : Fin 4 → ℝ := ![0, 1 / 20, 0, 0]
    IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel H) ∧
      ∀ (i_perp : Fin 2) (hk : IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4)
        (momentsMatrix vel H)),
        let F_b := boundaryDist (reducedMomentsPinv (by omega : 1 + 2 + 1 = 4)
          (momentsMatrix vel H)) u_b i_perp
          (boundaryNormalFlux (nsFlux (7 / 5) i_perp) u_b (boundaryDiffFluxExtrap d1 d2))
        kineticProjector 4 4 *ᵥ F_b = u_b ∧ H *ᵥ F_b = 0 ∧
          (kineticProjector 4 4 *ᵥ boundaryFlux vel i_perp F_b) 0 = 0 := by
  intro vel H u_b d1 d2
  have hQ : IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel H) := by
    rw [isInvertibleMomentsMatrix_def]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 1, 1, 1], ![-5, 5, 0, 0], ![0, 0, -5, 5], ![1, 1, -1, -1]]
    let M4_inv : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 4 : ℝ) • Matrix.of ![![1, -2 / 5, 0, 1], ![1, 2 / 5, 0, 1],
        ![1, 0, -2 / 5, -1], ![1, 0, 2 / 5, -1]]
    have hM4_mul : M4 * M4_inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M4, M4_inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hM4_inv_mul : M4_inv * M4 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M4, M4_inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    let K := M4 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let K_inv := M4_inv ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)
    have hK_u : IsUnit K :=
      ⟨⟨K, K_inv, by simp [K, K_inv, ← Matrix.mul_kronecker_mul, hM4_mul],
        by simp [K, K_inv, ← Matrix.mul_kronecker_mul, hM4_inv_mul]⟩, rfl⟩
    have hsq : momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (momentsMatrix vel H) = K := by
      ext ⟨w₁, r₁⟩ ⟨w₂, r₂⟩
      simp only [momentsMatrixSq_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply]
      have h0 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm (⟨0, by omega⟩, r₁) =
          (Sum.inl (Sum.inl r₁) : MomentRow 2 1 4) := momentRowEquiv_symm_zero (by omega) r₁
      have h1 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm (⟨1, by omega⟩, r₁) =
          (Sum.inl (Sum.inr (0, r₁)) : MomentRow 2 1 4) :=
        momentRowEquiv_symm_first (by omega) 0 r₁
      have h2 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm (⟨2, by omega⟩, r₁) =
          (Sum.inl (Sum.inr (1, r₁)) : MomentRow 2 1 4) :=
        momentRowEquiv_symm_first (by omega) 1 r₁
      have h3 : (momentRowEquiv (by omega : 1 + 2 + 1 = 4)).symm (⟨3, by omega⟩, r₁) =
          (Sum.inr (0, r₁) : MomentRow 2 1 4) := momentRowEquiv_symm_high (by omega) 0 r₁
      fin_cases w₁
      · dsimp only; rw [h0]
        fin_cases w₂ <;> simp [momentsMatrix_def, reducedMomentsMatrix_def,
          K, M4, Matrix.one_apply]
      · dsimp only; rw [h1]
        fin_cases w₂ <;> simp [momentsMatrix_def, reducedMomentsMatrix_def, firstOrderBlock_def,
          vel, K, M4, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_four, Matrix.one_apply, eq_comm]
      · dsimp only; rw [h2]
        fin_cases w₂ <;> simp [momentsMatrix_def, reducedMomentsMatrix_def, firstOrderBlock_def,
          vel, K, M4, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_four, Matrix.one_apply, eq_comm]
      · dsimp only; rw [h3]
        fin_cases w₂ <;> simp [momentsMatrix_def, H, K, M4, Matrix.one_apply]
    rwa [hsq]
  refine ⟨hQ, fun i_perp hk' ↦ ?_⟩
  refine ⟨kineticProjector_mulVec_boundaryDist (by omega) hk' u_b i_perp _,
    highMoment_mulVec_boundaryDist (by omega) hk' u_b i_perp _, ?_⟩
  refine (ns_boundaryFlux_mass_conservation (by omega) hk' (7 / 5) i_perp u_b d1 d2
    rfl rfl).2 ?_
  fin_cases i_perp <;> rfl

end NeumannBC

end Papers.arxiv_2312_16323
