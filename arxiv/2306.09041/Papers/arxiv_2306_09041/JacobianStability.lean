module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2306_09041.Equilibria
public import Papers.arxiv_2306_09041.Proposition1

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Appendix 1.2 & Section 4.1: Exact Jacobian Matrices and Interior Stability at $E_7$

Exact Fréchet derivatives of `vecField` and `reducedVecField` on the positive orthant and at the
interior equilibrium $E_7$, spectral and Hurwitz stability characterization of $J_2(E_7)$, sign
equivalence for Section 4.1 Eq. (14) (`\eqref{ineq1}`), and discrepancy witness for Appendix 1.2
Eq. (30) ($J_7$) in `arXiv:2306.09041v1`:

- **Derivatives** (`derivM1M1`, `derivM1B`, `derivM2M2`, `derivM2B`, `hasFDerivAt_vecField`,
  `hasFDerivAt_reducedVecField`): exact $3 \times 3$ and $2 \times 2$ Fréchet derivatives on the
  open positive orthant in the conserved `jacobian3D` / `jacobian2D` form of Proposition 1.
- **Interior equilibrium $E_7$** (`jacobian2DE7`, `hasFDerivAt_reducedVecField_eqE7`,
  `det_jacobian2DE7_pos`, `trace_jacobian2DE7_neg_iff`, `isHurwitzStable_jacobian2DE7_iff`,
  `charpoly_jacobian2DE7_disc_pos`, `isLocallyAsymptoticallyStable_reducedVecField_eqE7`,
  `trace_jacobian2DE7_pos_of_gt`): for $\alpha - \beta \ne 1$, $\det J_2(E_7) > 0$ and
  $\mathrm{disc}(\mathrm{charpoly}(J_2(E_7))) > 0$, while $J_2(E_7)$ is Hurwitz stable (and $E_7$
  locally asymptotically stable for `reducedVecField`) iff $\alpha - \beta < 1$.
- **Source correspondence & formalization notes** (`writtenEq14_sign_iff`,
  `writtenJ7_ne_trueJacobian`):
  verifies that Eq. (14) (`LD_preprint.tex`, lines 312–316) is equivalent to
  $\mathrm{Tr}(J_2(E_7)) < 0$ ($\alpha - \beta < 1$), and witnesses that printed $J_7$ in Eq. (30)
  (lines 585–600, printing $(b + 1)$ for $(\beta + 1)$ and omitting $\lambda$) disagrees with the
  true $(0, 0)$ entry of `jacobian3D` at `eqE7`.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Matrix Polynomial Set
open scoped Topology

/-! ### 1. Exact Fréchet Derivatives of `vecField` and `reducedVecField` -/

section Derivatives

/-- Partial derivative $\partial \dot m_1 / \partial m_1$ of `rhsM1 p m₁ b`. -/
@[expose] noncomputable def derivM1M1 (p : ModelParams) (m₁ b : ℝ) : ℝ :=
  p.rate * p.alpha * p.sM1 * m₁ ^ (p.alpha - 1) * b ^ (p.beta + 1) -
    p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m₁ ^ p.beta

theorem derivM1M1_def (p : ModelParams) (m₁ b : ℝ) :
    derivM1M1 p m₁ b =
      p.rate * p.alpha * p.sM1 * m₁ ^ (p.alpha - 1) * b ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m₁ ^ p.beta := rfl

@[simp, grind =]
theorem derivM1M1_apply (p : ModelParams) (m₁ b : ℝ) :
    derivM1M1 p m₁ b =
      p.rate * p.alpha * p.sM1 * m₁ ^ (p.alpha - 1) * b ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m₁ ^ p.beta := rfl

/-- Partial derivative $\partial \dot m_1 / \partial b$ of `rhsM1 p m₁ b`. -/
@[expose] noncomputable def derivM1B (p : ModelParams) (m₁ b : ℝ) : ℝ :=
  p.rate * (p.beta + 1) * p.sM1 * m₁ ^ p.alpha * b ^ p.beta -
    p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m₁ ^ (p.beta + 1)

theorem derivM1B_def (p : ModelParams) (m₁ b : ℝ) :
    derivM1B p m₁ b =
      p.rate * (p.beta + 1) * p.sM1 * m₁ ^ p.alpha * b ^ p.beta -
        p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m₁ ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem derivM1B_apply (p : ModelParams) (m₁ b : ℝ) :
    derivM1B p m₁ b =
      p.rate * (p.beta + 1) * p.sM1 * m₁ ^ p.alpha * b ^ p.beta -
        p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m₁ ^ (p.beta + 1) := rfl

/-- Partial derivative $\partial \dot m_2 / \partial m_2$ of `rhsM2 p m₂ b`. -/
@[expose] noncomputable def derivM2M2 (p : ModelParams) (m₂ b : ℝ) : ℝ :=
  p.rate * p.alpha * p.sM2 * m₂ ^ (p.alpha - 1) * b ^ (p.beta + 1) -
    p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m₂ ^ p.beta

theorem derivM2M2_def (p : ModelParams) (m₂ b : ℝ) :
    derivM2M2 p m₂ b =
      p.rate * p.alpha * p.sM2 * m₂ ^ (p.alpha - 1) * b ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m₂ ^ p.beta := rfl

@[simp, grind =]
theorem derivM2M2_apply (p : ModelParams) (m₂ b : ℝ) :
    derivM2M2 p m₂ b =
      p.rate * p.alpha * p.sM2 * m₂ ^ (p.alpha - 1) * b ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m₂ ^ p.beta := rfl

/-- Partial derivative $\partial \dot m_2 / \partial b$ of `rhsM2 p m₂ b`. -/
@[expose] noncomputable def derivM2B (p : ModelParams) (m₂ b : ℝ) : ℝ :=
  p.rate * (p.beta + 1) * p.sM2 * m₂ ^ p.alpha * b ^ p.beta -
    p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m₂ ^ (p.beta + 1)

theorem derivM2B_def (p : ModelParams) (m₂ b : ℝ) :
    derivM2B p m₂ b =
      p.rate * (p.beta + 1) * p.sM2 * m₂ ^ p.alpha * b ^ p.beta -
        p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m₂ ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem derivM2B_apply (p : ModelParams) (m₂ b : ℝ) :
    derivM2B p m₂ b =
      p.rate * (p.beta + 1) * p.sM2 * m₂ ^ p.alpha * b ^ p.beta -
        p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m₂ ^ (p.beta + 1) := rfl

private lemma hasFDerivAt_proj_rpow {n : ℕ} (i : Fin n) {x : Fin n → ℝ} (hx : 0 < x i)
    (q : ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ (z i) ^ q)
      ((q * (x i) ^ (q - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      x := by
  have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt (x := x)
  have hr := (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := q)).comp_hasFDerivAt x hpi
  convert hr using 1
  ext u
  simp

private lemma hasFDerivAt_flow_component (p : ModelParams) (s : ℝ) (i j : Fin 3)
    {x : Fin 3 → ℝ} (hi : 0 < x i) (hj : 0 < x j) :
    HasFDerivAt
      (fun z : Fin 3 → ℝ ↦
        z j * transitionProb p s (z i) (z j) - z i * transitionProb p p.sB (z j) (z i))
      ((p.rate * p.alpha * s * (x i) ^ (p.alpha - 1) * (x j) ^ (p.beta + 1) -
          p.rate * (p.beta + 1) * p.sB * (x j) ^ p.alpha * (x i) ^ p.beta) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i +
        (p.rate * (p.beta + 1) * s * (x i) ^ p.alpha * (x j) ^ p.beta -
          p.rate * p.alpha * p.sB * (x j) ^ (p.alpha - 1) * (x i) ^ (p.beta + 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x := by
  have hmemi : ∀ᶠ z in nhds x, 0 < z i :=
    ((continuous_apply i).tendsto x).eventually (eventually_gt_nhds hi)
  have hmemj : ∀ᶠ z in nhds x, 0 < z j :=
    ((continuous_apply j).tendsto x).eventually (eventually_gt_nhds hj)
  have hev : ∀ᶠ z in nhds x,
      (z j * transitionProb p s (z i) (z j) - z i * transitionProb p p.sB (z j) (z i)) =
        p.rate * s * (z i) ^ p.alpha * (z j) ^ (p.beta + 1) -
          p.rate * p.sB * (z j) ^ p.alpha * (z i) ^ (p.beta + 1) := by
    filter_upwards [hmemi, hmemj] with z hzi hzj
    rw [transitionProb_apply, transitionProb_apply,
      Real.rpow_add_one' hzj.le (by linarith [p.one_le_beta]),
      Real.rpow_add_one' hzi.le (by linarith [p.one_le_beta])]
    ring
  have h1 := ((hasFDerivAt_proj_rpow i hi p.alpha).const_mul (p.rate * s)).mul
    (hasFDerivAt_proj_rpow j hj (p.beta + 1))
  have h2 := ((hasFDerivAt_proj_rpow j hj p.alpha).const_mul (p.rate * p.sB)).mul
    (hasFDerivAt_proj_rpow i hi (p.beta + 1))
  refine (h1.sub h2).congr_of_eventuallyEq hev |>.congr_fderiv ?_
  ext u
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right]
  have hxj : x j ^ (p.beta + 1) = x j * x j ^ p.beta := by
    rw [Real.rpow_add_one' hj.le (by linarith [p.one_le_beta])]; ring
  have hxi : x i ^ (p.beta + 1) = x i * x i ^ p.beta := by
    rw [Real.rpow_add_one' hi.le (by linarith [p.one_le_beta])]; ring
  rw [hxj, hxi]
  ring

/-- Exact Fréchet derivative of `vecField p` at any strictly positive point `x` (`0 < x 0`,
`0 < x 1`, `0 < x 2`), equal to `jacobian3D (derivM1M1 p (x 0) (x 2)) 0 (derivM1B p (x 0) (x 2))
0 (derivM2M2 p (x 1) (x 2)) (derivM2B p (x 1) (x 2))`. -/
theorem hasFDerivAt_vecField (p : ModelParams) {x : Fin 3 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) :
    HasFDerivAt (vecField p)
      (LinearMap.toContinuousLinearMap
        (jacobian3D (derivM1M1 p (x 0) (x 2)) 0 (derivM1B p (x 0) (x 2))
          0 (derivM2M2 p (x 1) (x 2)) (derivM2B p (x 1) (x 2))).mulVecLin) x := by
  have h0 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ vecField p z 0)
      (derivM1M1 p (x 0) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        derivM1B p (x 0) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
      x := by
    simpa only [vecField_zero, rhsM1_def, derivM1M1_def, derivM1B_def] using
      hasFDerivAt_flow_component p p.sM1 0 2 hx0 hx2
  have h1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ vecField p z 1)
      (derivM2M2 p (x 1) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        derivM2B p (x 1) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
      x := by
    simpa only [vecField_one, rhsM2_def, derivM2M2_def, derivM2B_def] using
      hasFDerivAt_flow_component p p.sM2 1 2 hx1 hx2
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ vecField p z 2)
      (-(derivM1M1 p (x 0) (x 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
          derivM1B p (x 0) (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 +
        (derivM2M2 p (x 1) (x 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          derivM2B p (x 1) (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2))) x := by
    have heq : (fun z : Fin 3 → ℝ ↦ vecField p z 2) =
        fun z : Fin 3 → ℝ ↦ -(vecField p z 0 + vecField p z 1) := by
      ext z
      simp only [vecField_two, vecField_zero, vecField_one, rhsB_eq_neg_add]
    rw [heq]
    exact (h0.add h1).neg
  have hpi : HasFDerivAt (fun z : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ vecField p z i)
      (ContinuousLinearMap.pi ![
        derivM1M1 p (x 0) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
          derivM1B p (x 0) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2,
        derivM2M2 p (x 1) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          derivM2B p (x 1) (x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2,
        -(derivM1M1 p (x 0) (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
            derivM1B p (x 0) (x 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 +
          (derivM2M2 p (x 1) (x 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
            derivM2B p (x 1) (x 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2))]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  convert hpi using 1
  ext u i
  fin_cases i
  · simp [jacobian3D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [jacobian3D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [jacobian3D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Exact Fréchet derivative of the reduced 2D vector field `reducedVecField p` at any point
`y : Fin 2 → ℝ` inside the open simplex (`0 < y 0`, `0 < y 1`, `0 < 1 - y 0 - y 1`). -/
theorem hasFDerivAt_reducedVecField (p : ModelParams) {y : Fin 2 → ℝ}
    (hy0 : 0 < y 0) (hy1 : 0 < y 1) (hyb : 0 < 1 - y 0 - y 1) :
    HasFDerivAt (reducedVecField p)
      (LinearMap.toContinuousLinearMap
        (jacobian2D (derivM1M1 p (y 0) (1 - y 0 - y 1)) 0 (derivM1B p (y 0) (1 - y 0 - y 1))
          0 (derivM2M2 p (y 1) (1 - y 0 - y 1)) (derivM2B p (y 1) (1 - y 0 - y 1))).mulVecLin)
      y := by
  have h := hasFDerivAt_reducedSystem
    (hasFDerivAt_vecField p (x := embedSimplex y) hy0 hy1 hyb)
  have hfun : (fun z : Fin 2 → ℝ ↦ ![vecField p (embedSimplex z) 0,
      vecField p (embedSimplex z) 1]) = reducedVecField p := by
    ext z j
    fin_cases j <;> rfl
  rw [hfun] at h
  simpa only [embedSimplex_zero, embedSimplex_one, embedSimplex_two] using h

end Derivatives

/-! ### 2. Exact Spectral & Hurwitz Analysis at the Interior Equilibrium $E_7$ -/

section E7SpectralAnalysis

/-- The $2 \times 2$ reduced Jacobian matrix $J_2(E_7)$ evaluated at the interior equilibrium. -/
@[expose] noncomputable def jacobian2DE7 (p : ModelParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  let m₁ := eqE7 p 0
  let m₂ := eqE7 p 1
  let b := eqE7 p 2
  jacobian2D (derivM1M1 p m₁ b) 0 (derivM1B p m₁ b) 0 (derivM2M2 p m₂ b) (derivM2B p m₂ b)

theorem jacobian2DE7_def (p : ModelParams) :
    jacobian2DE7 p =
      jacobian2D (derivM1M1 p (eqE7 p 0) (eqE7 p 2)) 0 (derivM1B p (eqE7 p 0) (eqE7 p 2))
        0 (derivM2M2 p (eqE7 p 1) (eqE7 p 2)) (derivM2B p (eqE7 p 1) (eqE7 p 2)) := rfl

@[simp, grind =]
theorem jacobian2DE7_zero_zero (p : ModelParams) :
    jacobian2DE7 p 0 0 =
      (p.rate * p.alpha * p.sM1 * eqE7 p 0 ^ (p.alpha - 1) * eqE7 p 2 ^ (p.beta + 1) -
          p.rate * (p.beta + 1) * p.sB * eqE7 p 2 ^ p.alpha * eqE7 p 0 ^ p.beta) -
        (p.rate * (p.beta + 1) * p.sM1 * eqE7 p 0 ^ p.alpha * eqE7 p 2 ^ p.beta -
          p.rate * p.alpha * p.sB * eqE7 p 2 ^ (p.alpha - 1) * eqE7 p 0 ^ (p.beta + 1)) := rfl

@[simp, grind =]
theorem jacobian2DE7_zero_one (p : ModelParams) :
    jacobian2DE7 p 0 1 =
      p.rate * p.alpha * p.sB * eqE7 p 2 ^ (p.alpha - 1) * eqE7 p 0 ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sM1 * eqE7 p 0 ^ p.alpha * eqE7 p 2 ^ p.beta := by
  simp only [jacobian2DE7_def, jacobian2D_zero_one, derivM1B_apply, zero_sub, neg_sub]

@[simp, grind =]
theorem jacobian2DE7_one_zero (p : ModelParams) :
    jacobian2DE7 p 1 0 =
      p.rate * p.alpha * p.sB * eqE7 p 2 ^ (p.alpha - 1) * eqE7 p 1 ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sM2 * eqE7 p 1 ^ p.alpha * eqE7 p 2 ^ p.beta := by
  simp only [jacobian2DE7_def, jacobian2D_one_zero, derivM2B_apply, zero_sub, neg_sub]

@[simp, grind =]
theorem jacobian2DE7_one_one (p : ModelParams) :
    jacobian2DE7 p 1 1 =
      (p.rate * p.alpha * p.sM2 * eqE7 p 1 ^ (p.alpha - 1) * eqE7 p 2 ^ (p.beta + 1) -
          p.rate * (p.beta + 1) * p.sB * eqE7 p 2 ^ p.alpha * eqE7 p 1 ^ p.beta) -
        (p.rate * (p.beta + 1) * p.sM2 * eqE7 p 1 ^ p.alpha * eqE7 p 2 ^ p.beta -
          p.rate * p.alpha * p.sB * eqE7 p 2 ^ (p.alpha - 1) * eqE7 p 1 ^ (p.beta + 1)) := rfl

/-- Balancing identity for derivatives at $E_7$: whenever $b P_{B,M} = m P_{M,B}$,
$\partial (\dot m)/\partial m = -(\beta + 1 - \alpha) K / m$ and
$\partial (\dot m)/\partial b = +(\beta + 1 - \alpha) K / b$ for
$K = \lambda s m^\alpha b^{\beta+1}$. -/
private lemma deriv_at_balanced {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1)
    {s m b : ℝ} (hs : 0 < s) (hm : 0 < m) (hb : 0 < b)
    (hmb : m = (s / p.sB) ^ deltaExp p * b) :
    let K := p.rate * s * m ^ p.alpha * b ^ (p.beta + 1)
    (p.rate * p.alpha * s * m ^ (p.alpha - 1) * b ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m ^ p.beta) =
      (-p.alpha + p.beta + 1) * (-K / m) ∧
    (p.rate * (p.beta + 1) * s * m ^ p.alpha * b ^ p.beta -
        p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m ^ (p.beta + 1)) =
      (-p.alpha + p.beta + 1) * (K / b) := by
  intro K
  have hbal := (flow_eq_zero_iff_ratio hαβ hs hm hb).mpr hmb
  rw [transitionProb_apply, transitionProb_apply] at hbal
  have hba : b * (p.rate * s * m ^ p.alpha * b ^ p.beta) =
      p.rate * s * m ^ p.alpha * b ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hb.le (by linarith [p.one_le_beta])]; ring
  have hma : m * (p.rate * p.sB * b ^ p.alpha * m ^ p.beta) =
      p.rate * p.sB * b ^ p.alpha * m ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hm.le (by linarith [p.one_le_beta])]; ring
  have hKeq : K = p.rate * p.sB * b ^ p.alpha * m ^ (p.beta + 1) := by
    dsimp only [K]; linarith [hbal, hba, hma]
  have h1 : p.rate * p.alpha * s * m ^ (p.alpha - 1) * b ^ (p.beta + 1) =
      p.alpha * K / m := by
    rw [Real.rpow_sub hm, Real.rpow_one]
    dsimp only [K]; field_simp [hm.ne']
  have h2 : p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m ^ p.beta =
      (p.beta + 1) * K / m := by
    rw [hKeq, Real.rpow_add_one' hm.le (by linarith [p.one_le_beta])]
    field_simp [hm.ne']
  have h3 : p.rate * (p.beta + 1) * s * m ^ p.alpha * b ^ p.beta =
      (p.beta + 1) * K / b := by
    dsimp only [K]
    rw [Real.rpow_add_one' hb.le (by linarith [p.one_le_beta])]
    field_simp [hb.ne']
  have h4 : p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m ^ (p.beta + 1) =
      p.alpha * K / b := by
    rw [hKeq, Real.rpow_sub hb, Real.rpow_one]
    field_simp [hb.ne']
  constructor
  · rw [h1, h2]; ring
  · rw [h3, h4]; ring

private lemma eqE7_ratio_zero (p : ModelParams) :
    eqE7 p 0 = (p.sM1 / p.sB) ^ deltaExp p * eqE7 p 2 := by
  simp only [eqE7_def, Matrix.cons_val_zero, Matrix.cons_val]
  ring

private lemma eqE7_ratio_one (p : ModelParams) :
    eqE7 p 1 = (p.sM2 / p.sB) ^ deltaExp p * eqE7 p 2 := by
  simp only [eqE7_def, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma jacobian2DE7_entries {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    let m₁ := eqE7 p 0
    let m₂ := eqE7 p 1
    let b := eqE7 p 2
    let c := -p.alpha + p.beta + 1
    let K₁ := p.rate * p.sM1 * m₁ ^ p.alpha * b ^ (p.beta + 1)
    let K₂ := p.rate * p.sM2 * m₂ ^ p.alpha * b ^ (p.beta + 1)
    jacobian2DE7 p 0 0 = -c * K₁ * (1 / m₁ + 1 / b) ∧
    jacobian2DE7 p 0 1 = -c * K₁ * (1 / b) ∧
    jacobian2DE7 p 1 0 = -c * K₂ * (1 / b) ∧
    jacobian2DE7 p 1 1 = -c * K₂ * (1 / m₂ + 1 / b) := by
  intro m₁ m₂ b c K₁ K₂
  obtain ⟨hm₁, hm₂, hb, _⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  obtain ⟨h11, h1b⟩ := deriv_at_balanced hαβ p.sM1_pos hm₁ hb (eqE7_ratio_zero p)
  obtain ⟨h22, h2b⟩ := deriv_at_balanced hαβ p.sM2_pos hm₂ hb (eqE7_ratio_one p)
  have h00 : jacobian2DE7 p 0 0 = -c * K₁ * (1 / m₁ + 1 / b) := by
    simp only [jacobian2DE7_def, jacobian2D_zero_zero, derivM1M1_def, derivM1B_def]
    rw [h11, h1b]; ring
  have h01 : jacobian2DE7 p 0 1 = -c * K₁ * (1 / b) := by
    simp only [jacobian2DE7_def, jacobian2D_zero_one, derivM1B_def]
    rw [h1b]; ring
  have h10 : jacobian2DE7 p 1 0 = -c * K₂ * (1 / b) := by
    simp only [jacobian2DE7_def, jacobian2D_one_zero, derivM2B_def]
    rw [h2b]; ring
  have h11' : jacobian2DE7 p 1 1 = -c * K₂ * (1 / m₂ + 1 / b) := by
    simp only [jacobian2DE7_def, jacobian2D_one_one, derivM2M2_def, derivM2B_def]
    rw [h22, h2b]; ring
  exact ⟨h00, h01, h10, h11'⟩

/-- Exact Fréchet derivative of `reducedVecField p` at the interior equilibrium
`(eqE7 p 0, eqE7 p 1)`. -/
theorem hasFDerivAt_reducedVecField_eqE7 (p : ModelParams) :
    HasFDerivAt (reducedVecField p)
      (LinearMap.toContinuousLinearMap (jacobian2DE7 p).mulVecLin) ![eqE7 p 0, eqE7 p 1] := by
  obtain ⟨hm₁, hm₂, hb, hsum⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  have hb_eq : 1 - eqE7 p 0 - eqE7 p 1 = eqE7 p 2 := by linarith
  have h := hasFDerivAt_reducedVecField p (y := ![eqE7 p 0, eqE7 p 1])
    hm₁ hm₂ (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hb_eq, jacobian2DE7_def] using h

private lemma eqE7_flux_pos (p : ModelParams) :
    0 < p.rate * p.sM1 * eqE7 p 0 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1) ∧
    0 < p.rate * p.sM2 * eqE7 p 1 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1) := by
  obtain ⟨hm₁, hm₂, hb, _⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  have h0 : 0 < eqE7 p 0 ^ p.alpha := Real.rpow_pos_of_pos hm₁ _
  have h1 : 0 < eqE7 p 1 ^ p.alpha := Real.rpow_pos_of_pos hm₂ _
  have h2 : 0 < eqE7 p 2 ^ (p.beta + 1) := Real.rpow_pos_of_pos hb _
  exact ⟨by positivity [p.rate_pos, p.sM1_pos], by positivity [p.rate_pos, p.sM2_pos]⟩

/-- For every parameter choice with $\alpha - \beta \ne 1$, the determinant of $J_2(E_7)$ is
strictly positive:
$$\det J_2(E_7) = (\beta + 1 - \alpha)^2 K_1 K_2 \left(\frac{1}{m_1^* m_2^*} +
\frac{1}{m_1^* b^*} + \frac{1}{m_2^* b^*}\right) > 0.$$ -/
theorem det_jacobian2DE7_pos {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    0 < (jacobian2DE7 p).det := by
  obtain ⟨hm₁, hm₂, hb, _⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  obtain ⟨h00, h01, h10, h11⟩ := jacobian2DE7_entries hαβ
  obtain ⟨hK₁, hK₂⟩ := eqE7_flux_pos p
  set c := -p.alpha + p.beta + 1
  set K₁ := p.rate * p.sM1 * eqE7 p 0 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  set K₂ := p.rate * p.sM2 * eqE7 p 1 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  have hc_ne : c ≠ 0 := fun h ↦ hαβ (by linarith)
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hid :
      (-c * K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2)) * (-c * K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2)) -
        (-c * K₁ * (1 / eqE7 p 2)) * (-c * K₂ * (1 / eqE7 p 2)) =
      c ^ 2 * K₁ * K₂ *
        (1 / (eqE7 p 0 * eqE7 p 1) + 1 / (eqE7 p 0 * eqE7 p 2) +
          1 / (eqE7 p 1 * eqE7 p 2)) := by
    ring
  rw [hid]
  positivity [sq_pos_of_ne_zero hc_ne]

/-- Exact trace criterion for $J_2(E_7)$ (and hence for $J_1(E_7)$):
for $\alpha - \beta \ne 1$, $\mathrm{Tr}(J_2(E_7)) < 0$ holds **if and only if**
$\alpha - \beta < 1$. -/
theorem trace_jacobian2DE7_neg_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    (jacobian2DE7 p).trace < 0 ↔ p.alpha - p.beta < 1 := by
  obtain ⟨hm₁, hm₂, hb, _⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  obtain ⟨h00, _, _, h11⟩ := jacobian2DE7_entries hαβ
  obtain ⟨hK₁, hK₂⟩ := eqE7_flux_pos p
  set c := -p.alpha + p.beta + 1
  set K₁ := p.rate * p.sM1 * eqE7 p 0 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  set K₂ := p.rate * p.sM2 * eqE7 p 1 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  have hsum_pos :
      0 < K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2) + K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2) := by
    positivity
  rw [Matrix.trace_fin_two, h00, h11]
  have hfac :
      -c * K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2) + -c * K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2) =
        -c * (K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2) + K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2)) := by
    ring
  rw [hfac]
  constructor
  · intro hneg
    have hc_pos : 0 < c := by nlinarith
    linarith
  · intro hlt
    have hc_pos : 0 < c := by linarith
    nlinarith

/-- **Exact Hurwitz stability equivalence at $E_7$**: for $\alpha - \beta \ne 1$, the reduced
$2 \times 2$ Jacobian $J_2(E_7)$ is Hurwitz stable (all eigenvalues have strictly negative real
part) **if and only if** $\alpha - \beta < 1$. -/
theorem isHurwitzStable_jacobian2DE7_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    (jacobian2DE7 p).IsHurwitzStable ↔ p.alpha - p.beta < 1 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_jacobian2DE7_neg_iff hαβ]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, det_jacobian2DE7_pos hαβ⟩⟩

/-- **Positivity of the discriminant at $E_7$**: the quadratic characteristic polynomial of
$J_2(E_7)$ has strictly positive discriminant, so all eigenvalues of $J_2(E_7)$ (and hence of
$J_1(E_7)$) are purely real. -/
theorem charpoly_jacobian2DE7_disc_pos {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    0 < (jacobian2DE7 p).trace ^ 2 - 4 * (jacobian2DE7 p).det := by
  obtain ⟨_, _, hb, _⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  obtain ⟨h00, h01, h10, h11⟩ := jacobian2DE7_entries hαβ
  obtain ⟨hK₁, hK₂⟩ := eqE7_flux_pos p
  set c := -p.alpha + p.beta + 1
  set K₁ := p.rate * p.sM1 * eqE7 p 0 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  set K₂ := p.rate * p.sM2 * eqE7 p 1 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  have hc_ne : c ≠ 0 := fun h ↦ hαβ (by linarith)
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]
  have hdisc :
      (-c * K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2) + -c * K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2)) ^ 2 -
        4 * ((-c * K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2)) *
            (-c * K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2)) -
          (-c * K₁ * (1 / eqE7 p 2)) * (-c * K₂ * (1 / eqE7 p 2))) =
      c ^ 2 * ((K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2) -
        K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2)) ^ 2 + 4 * K₁ * K₂ / (eqE7 p 2) ^ 2) := by
    ring
  rw [hdisc]
  have hsq : 0 ≤ (K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2) -
      K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2)) ^ 2 := sq_nonneg _
  have hterm : 0 < 4 * K₁ * K₂ / (eqE7 p 2) ^ 2 := by positivity
  exact mul_pos (sq_pos_of_ne_zero hc_ne) (by linarith)

private noncomputable def prodFinTwoEquiv : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ![z.1, z.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> rfl }

/-- **Local asymptotic stability of $E_7$ for ALL $\alpha - \beta < 1$** (via the planar indirect
Lyapunov theorem `ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz`):
for every parameter choice satisfying $\alpha - \beta < 1$, the interior equilibrium
$(m_1^*, m_2^*)$ is locally asymptotically stable for the reduced 2D ODE
$\dot y = \mathrm{reducedVecField}\, p\, y$. -/
theorem isLocallyAsymptoticallyStable_reducedVecField_eqE7 {p : ModelParams}
    (hαβ : p.alpha - p.beta < 1) :
    ODE.IsLocallyAsymptoticallyStable
      (fun z : ℝ × ℝ ↦
        let v := reducedVecField p ![z.1, z.2]
        (v 0, v 1))
      (eqE7 p 0, eqE7 p 1) := by
  have hne : p.alpha - p.beta ≠ 1 := ne_of_lt hαβ
  have h0 : reducedVecField p ![eqE7 p 0, eqE7 p 1] = 0 := by
    have he := congrFun (vecField_eqE7 hne)
    have hsum : eqE7 p 0 + eqE7 p 1 + eqE7 p 2 = 1 :=
      (mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)).2.2.2
    have hb : 1 - eqE7 p 0 - eqE7 p 1 = eqE7 p 2 := by linarith
    ext i
    fin_cases i
    · simpa [reducedVecField_zero, vecField_zero, hb] using he 0
    · simpa [reducedVecField_one, vecField_one, hb] using he 1
  have hf0 : (let v := reducedVecField p ![eqE7 p 0, eqE7 p 1]; (v 0, v 1)) = (0, 0) :=
    Prod.ext (congrFun h0 0) (congrFun h0 1)
  have hf' : HasFDerivAt (fun z : ℝ × ℝ ↦ let v := reducedVecField p ![z.1, z.2]; (v 0, v 1))
      (ODE.prodMatrixCLM (jacobian2DE7 p)) (eqE7 p 0, eqE7 p 1) := by
    have hpi : HasFDerivAt (reducedVecField p)
        (LinearMap.toContinuousLinearMap (jacobian2DE7 p).mulVecLin) ![eqE7 p 0, eqE7 p 1] :=
      hasFDerivAt_reducedVecField_eqE7 p
    have heq : (fun z : ℝ × ℝ ↦ let v := reducedVecField p ![z.1, z.2]; (v 0, v 1)) =
        (fun z : ℝ × ℝ ↦ (prodFinTwoEquiv.symm (reducedVecField p (prodFinTwoEquiv z)))) := by
      ext z <;> rfl
    rw [heq]
    have hcomp := (prodFinTwoEquiv.symm.toContinuousLinearMap.hasFDerivAt).comp
      (eqE7 p 0, eqE7 p 1)
      (hpi.comp (eqE7 p 0, eqE7 p 1) prodFinTwoEquiv.toContinuousLinearMap.hasFDerivAt)
    have hclm : ODE.prodMatrixCLM (jacobian2DE7 p) =
        (prodFinTwoEquiv.symm.toContinuousLinearMap.comp
          ((LinearMap.toContinuousLinearMap (jacobian2DE7 p).mulVecLin).comp
            prodFinTwoEquiv.toContinuousLinearMap)) := by
      apply ContinuousLinearMap.ext
      intro ⟨u₁, u₂⟩
      ext <;> simp [ODE.prodMatrixCLM_apply, prodFinTwoEquiv, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    exact hclm ▸ hcomp
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0 hf'
    ((trace_jacobian2DE7_neg_iff hne).mpr hαβ) (det_jacobian2DE7_pos hne)

/-- **Instability of $E_7$ when $\alpha - \beta > 1$**: both eigenvalues of $J_2(E_7)$ are
strictly positive real numbers (trace $> 0$, det $> 0$, disc $> 0$). -/
theorem trace_jacobian2DE7_pos_of_gt {p : ModelParams} (hαβ : 1 < p.alpha - p.beta) :
    0 < (jacobian2DE7 p).trace := by
  have hne : p.alpha - p.beta ≠ 1 := ne_of_gt hαβ
  obtain ⟨hm₁, hm₂, hb, _⟩ := mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)
  obtain ⟨h00, _, _, h11⟩ := jacobian2DE7_entries hne
  obtain ⟨hK₁, hK₂⟩ := eqE7_flux_pos p
  set c := -p.alpha + p.beta + 1
  set K₁ := p.rate * p.sM1 * eqE7 p 0 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  set K₂ := p.rate * p.sM2 * eqE7 p 1 ^ p.alpha * eqE7 p 2 ^ (p.beta + 1)
  have hc_neg : c < 0 := by linarith
  rw [Matrix.trace_fin_two, h00, h11]
  have hsum_pos : 0 < K₁ * (1 / eqE7 p 0 + 1 / eqE7 p 2) + K₂ * (1 / eqE7 p 1 + 1 / eqE7 p 2) := by
    positivity
  nlinarith

end E7SpectralAnalysis

/-! ### 3. Section 4.1 Sign Equivalence and Appendix 1.2 Discrepancy Witness -/

section DiscrepancyWitnesses

private lemma neg_inv_delta_lt_zero_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    1 / (-deltaExp p) < 0 ↔ p.alpha - p.beta < 1 := by
  rw [one_div, inv_lt_zero, neg_lt_zero]
  exact ⟨fun hδ ↦ by
    by_contra hge
    have hgt : 1 < p.alpha - p.beta := lt_of_le_of_ne (not_lt.mp hge) hαβ.symm
    exact (deltaExp_neg hgt).not_gt hδ,
    fun hlt ↦ deltaExp_pos hlt⟩

/-- Sign equivalence for the cleared-factor trace inequality at $E_7$: because the positive
power factors are strictly positive, the inequality holds if and only if
$\mathrm{Tr}(J_2(E_7)) < 0$ (equivalently, $\alpha - \beta < 1$). -/
theorem writtenEq14_sign_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    let δ := deltaExp p
    let printedSum :=
      p.sM1 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) /
          p.sB ^ (p.alpha / (-p.alpha + p.beta + 1)) +
        p.sM2 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) /
          p.sB ^ (p.alpha / (-p.alpha + p.beta + 1)) +
        p.sM1 ^ (p.beta / (-p.alpha + p.beta + 1)) /
          p.sB ^ ((p.alpha - 1) / (-p.alpha + p.beta + 1)) +
        p.sM2 ^ (p.beta / (-p.alpha + p.beta + 1)) /
          p.sB ^ ((p.alpha - 1) / (-p.alpha + p.beta + 1))
    let printed := (1 / (-δ)) * (p.sM1 / p.sB) ^ (-δ) * (p.sM2 / p.sB) ^ (-δ) * printedSum
    (printed < 0 ↔ (jacobian2DE7 p).trace < 0) ∧
      ((jacobian2DE7 p).trace < 0 ↔ p.alpha - p.beta < 1) := by
  intro δ printedSum printed
  have h1 : 0 < (p.sM1 / p.sB) ^ (-δ) := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have h2 : 0 < (p.sM2 / p.sB) ^ (-δ) := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hsum : 0 < printedSum := by
    have ha : 0 < p.sM1 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) :=
      Real.rpow_pos_of_pos p.sM1_pos _
    have hb : 0 < p.sM2 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) :=
      Real.rpow_pos_of_pos p.sM2_pos _
    have hc : 0 < p.sM1 ^ (p.beta / (-p.alpha + p.beta + 1)) := Real.rpow_pos_of_pos p.sM1_pos _
    have hd : 0 < p.sM2 ^ (p.beta / (-p.alpha + p.beta + 1)) := Real.rpow_pos_of_pos p.sM2_pos _
    have he : 0 < p.sB ^ (p.alpha / (-p.alpha + p.beta + 1)) := Real.rpow_pos_of_pos p.sB_pos _
    have hf : 0 < p.sB ^ ((p.alpha - 1) / (-p.alpha + p.beta + 1)) :=
      Real.rpow_pos_of_pos p.sB_pos _
    dsimp only [printedSum]
    positivity
  have hpos_fac : 0 < (p.sM1 / p.sB) ^ (-δ) * (p.sM2 / p.sB) ^ (-δ) * printedSum := by positivity
  have hprinted_iff : printed < 0 ↔ p.alpha - p.beta < 1 := by
    have hmul : printed = (1 / (-δ)) * ((p.sM1 / p.sB) ^ (-δ) * (p.sM2 / p.sB) ^ (-δ) *
        printedSum) := by
      dsimp only [printed]; ring
    rw [hmul, mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hlt, _⟩)
      · exact False.elim (hneg.not_ge hpos_fac.le)
      · exact (neg_inv_delta_lt_zero_iff hαβ).mp hlt
    · intro hlt
      exact Or.inr ⟨(neg_inv_delta_lt_zero_iff hαβ).mpr hlt, hpos_fac⟩
  rw [trace_jacobian2DE7_neg_iff hαβ]
  exact ⟨hprinted_iff, Iff.rfl⟩

/-- Witness on the simulation parameters $s_{M_1} = 0.3, s_{M_2} = 0.7, \lambda = 400$ with
$s_B = 0.5, \alpha = 1, \beta = 1$ showing that the printed $(0, 0)$ entry of $J_7$
(which prints $(b + 1)$ instead of $(\beta + 1)$ and omits $\lambda$) disagrees with the true
$(0, 0)$ partial derivative $\partial \dot m_1 / \partial m_1$ of `vecField p` at `eqE7 p`. -/
theorem writtenJ7_ne_trueJacobian :
    let p := simulationParams (1 / 2) 1 1 (by norm_num) (by norm_num) le_rfl le_rfl
    let m₁ := eqE7 p 0
    let m₂ := eqE7 p 1
    let b := eqE7 p 2
    let trueJ := jacobian3D (derivM1M1 p m₁ b) 0 (derivM1B p m₁ b)
      0 (derivM2M2 p m₂ b) (derivM2B p m₂ b)
    let printed00 := p.alpha * p.sM1 * m₁ ^ p.alpha * b ^ (p.beta + 1) / m₁ -
      p.sB * m₁ ^ (p.beta + 1) * b ^ p.alpha * (b + 1) / m₁
    printed00 ≠ trueJ 0 0 := by
  intro p m₁ m₂ b trueJ printed00
  simp only [printed00, trueJ, jacobian3D_apply, Matrix.cons_val_zero, derivM1M1_def,
    m₁, b, eqE7_def, deltaExp_def, p,
    simulationParams_rate, simulationParams_sM1, simulationParams_sM2,
    simulationParams_sB, simulationParams_alpha, simulationParams_beta]
  norm_num

end DiscrepancyWitnesses

end Papers.arxiv_2306_09041
