module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Blanco, F. Jiménez Alburquerque, J. de
   Lucas, C. Sardón, "Geometry preserving numerical methods for physical systems with
   finite-dimensional Lie algebras", arXiv:2308.00820, https://arxiv.org/abs/2308.00820, DOI:
   https://doi.org/10.1007/s00332-023-10000-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.CayleyKlein
public import PaperLib.Geometry.Lie.Magnus
public import PaperLib.NumericalAnalysis.TimeIntegration.LieGroupIntegrators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.Normed

/-!
# Formula Discrepancies, Counterexamples, and Repairs for `arXiv:2308.00820v2`

This module formalizes concrete counterexamples on genuine carriers satisfying all standing
assumptions of L. Blanco, F. Jiménez Alburquerque, J. de Lucas, and C. Sardón,
*"Geometry preserving numerical methods for physical systems with finite-dimensional Lie
algebras"* (`arXiv:2308.00820v2`), together with the corresponding sharp repair theorems, for
the five typographical and indexing discrepancies documented in `README.md#formalization-notes`:

1. **Section 2.2.1 (flow $\Phi_2$ and action in equation (2.15))**:
   spurious factor $e^t$ in the $x$-component of $\Phi_2$ and reciprocal exponent $1/(k - 1)$
   instead of $1/(1 - k)$ in $\Phi_2$ and $\varphi(\mathrm{diag}(a, b), (x, y))$.
2. **Section 2.2.1 & Section 6 (induced abelian Lie-algebra ODE)**:
   extra factor $\Lambda$ on the right-hand side of $\Lambda'(t) = \mathrm{diag}(b_1, b_2)\Lambda$
   instead of $\Lambda'(t) = \mathrm{diag}(b_1(t), b_2(t))$.
3. **Section 3 (third Magnus term $H_2(t)$ following equation (3.10))**:
   reused dummy variable $\xi_2$ in the nested integral of $H_2(t)$, collapsing the outer
   $\xi_2$-integral instead of integrating over $0 \le \xi_3 \le \xi_2 \le \xi_1 \le t$.
4. **Section 4 Algorithm 1 & Section 5 Step 7 (manifold update)**:
   applying the cumulative group element $Y_{k+1} = \exp(\Omega_k) Y_k$ to the running state
   $x_{k+1} = \varphi(Y_{k+1}, x_k)$ instead of incremental
   $x_{k+1} = \varphi(\exp(\Omega_k), x_k)$.
5. **Section 5.1 (Cayley--Klein opposite brackets, signs, and $\lambda_2$ entry)**:
   omitted minus signs in $[M_{J_{12}}, M_{P_1}]$ and $[M_{J_{12}}, M_{P_2}]$ relative to
   equation (5.1), sign reversal relative to equation (5.4) in
   $\exp(\lambda_1 M_{P_1})\exp(\lambda_2 M_{P_2})\exp(\lambda_3 M_{J_{12}})$, and recovery of
   $\lambda_2$ from $g_{13}$ (`(0, 2)`) instead of $g_{31}$ (`(2, 0)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_00820

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval Matrix Matrix.Norms.Operator

noncomputable section

/-! ### 1. Erratum 1: Bernoulli Flow $\Phi_2$ and Action `\eqref{eq:LieGroupAct}` (§2.2.1) -/

section Erratum1

/-- Printed flow $\Phi_2^{\mathrm{printed}}(k, t, (x, y)) =
`(x * exp t, (y ^ (1 - k) + (1 - k) * t) ^ (1 / (k - 1)))` from Section 2.2.1. -/
def printedBernoulliFlow2 (k : ℤ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.exp t,
    (p.2 ^ (1 - k) + ((1 - k : ℤ) : ℝ) * t) ^ (1 / ((k : ℝ) - 1)))

/-- Printed Lie group action $\varphi^{\mathrm{printed}}$ from `\eqref{eq:LieGroupAct}` for
`a, b > 0`. -/
def printedBernoulliAction (k : ℤ) (g : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * g.1,
    (p.2 ^ (1 - k) + ((1 - k : ℤ) : ℝ) * Real.log g.2) ^ (1 / ((k : ℝ) - 1)))

/-- Repaired flow $\Phi_2(k, t, (x, y)) =
`(x, (y ^ (1 - k) + (1 - k) * t) ^ (1 / (1 - k)))` integrating $X_2 = y^k \partial_y$. -/
def repairedBernoulliFlow2 (k : ℤ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1,
    (p.2 ^ (1 - k) + ((1 - k : ℤ) : ℝ) * t) ^ (1 / (1 - (k : ℝ))))

/-- Repaired Lie group action $\varphi(\mathrm{diag}(a, b), (x, y))$ for `a, b > 0`. -/
def repairedBernoulliAction (k : ℤ) (g : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * g.1,
    (p.2 ^ (1 - k) + ((1 - k : ℤ) : ℝ) * Real.log g.2) ^ (1 / (1 - (k : ℝ))))

private lemma sqrt_two_ne_inv : Real.sqrt 2 ≠ (Real.sqrt 2)⁻¹ := by
  intro h
  have hmul : Real.sqrt 2 * Real.sqrt 2 = Real.sqrt 2 * (Real.sqrt 2)⁻¹ := congrArg _ h
  rw [Real.mul_self_sqrt (by norm_num),
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))] at hmul
  norm_num at hmul

/-- **Counterexample for Erratum 1**: for odd `k = 3`, `(x, y) = (1, 1 / 2)`, `t = 1`
(`b = exp 1 > 0`), `printedBernoulliFlow2` changes the first coordinate from `1` to `exp 1 ≠ 1`,
sends the second coordinate to `2 ^ (1 / 2)` instead of `2 ^ (-1 / 2)`, and at `(1, -1), t = 0`
fails the identity flow law `Φ₂(0, p) = p`. -/
theorem erratum1_counterexample :
    Odd (3 : ℤ) ∧
    (printedBernoulliFlow2 3 1 (1, 1 / 2)).1 ≠ 1 ∧
    (printedBernoulliFlow2 3 1 (1, 1 / 2)).2 ≠ (repairedBernoulliFlow2 3 1 (1, 1 / 2)).2 ∧
    (printedBernoulliAction 3 (1, Real.exp 1) (1, 1 / 2)).2 ≠
      (repairedBernoulliAction 3 (1, Real.exp 1) (1, 1 / 2)).2 ∧
    printedBernoulliFlow2 3 0 (1, -1) ≠ (1, -1) := by
  refine ⟨⟨1, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · simp only [printedBernoulliFlow2, one_mul, ne_eq]
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  · have hbase : (1 / 2 : ℝ) ^ (1 - (3 : ℤ)) + ((1 - (3 : ℤ) : ℤ) : ℝ) * 1 = 2 := by
      norm_num
    simp only [printedBernoulliFlow2, repairedBernoulliFlow2, hbase, ne_eq]
    norm_num [Real.rpow_neg, ← Real.sqrt_eq_rpow]
    exact sqrt_two_ne_inv
  · have hbase :
        (1 / 2 : ℝ) ^ (1 - (3 : ℤ)) + ((1 - (3 : ℤ) : ℤ) : ℝ) * Real.log (Real.exp 1) = 2 := by
      rw [Real.log_exp]; norm_num
    simp only [printedBernoulliAction, repairedBernoulliAction, hbase, ne_eq]
    norm_num [Real.rpow_neg, ← Real.sqrt_eq_rpow]
    exact sqrt_two_ne_inv
  · intro h
    have h2 := congrArg Prod.snd h
    simp only [printedBernoulliFlow2] at h2
    norm_num at h2

/-- **Sharp repair for Erratum 1**: for any integer `k ≠ 1`, `x ∈ ℝ`, and `y > 0`,
`repairedBernoulliFlow2 k` satisfies `Φ₂(0, (x, y)) = (x, y)`, agrees with
`repairedBernoulliAction k (1, Real.exp t)`, and solves `dx/dt = 0`, `dy/dt = y ^ k` on the
local existence domain `0 < y ^ (1 - k) + (1 - k) * t`. -/
theorem erratum1_repair {k : ℤ} (hk : k ≠ 1) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    repairedBernoulliFlow2 k 0 (x, y) = (x, y) ∧
    (∀ t : ℝ, repairedBernoulliAction k (1, Real.exp t) (x, y) =
      repairedBernoulliFlow2 k t (x, y)) ∧
    (∀ t : ℝ, 0 < y ^ (1 - k) + ((1 - k : ℤ) : ℝ) * t →
      HasDerivAt (fun u ↦ (repairedBernoulliFlow2 k u (x, y)).2)
        ((repairedBernoulliFlow2 k t (x, y)).2 ^ k) t) := by
  have hk_real : 1 - (k : ℝ) ≠ 0 := by
    intro h
    have hk1 : (k : ℝ) = (1 : ℤ) := by
      have : (k : ℝ) = 1 := (sub_eq_zero.mp h).symm
      simpa using this
    exact hk (Int.cast_injective hk1)
  refine ⟨?_, ?_, ?_⟩
  · ext
    · simp [repairedBernoulliFlow2]
    · simp only [repairedBernoulliFlow2, mul_zero, add_zero, ← Real.rpow_intCast y (1 - k),
        Int.cast_sub, Int.cast_one, ← Real.rpow_mul hy.le]
      rw [mul_one_div_cancel hk_real, Real.rpow_one]
  · intro t
    simp [repairedBernoulliAction, repairedBernoulliFlow2, Real.log_exp]
  · intro t ht
    set g : ℝ → ℝ := fun u ↦ y ^ (1 - k) + ((1 - k : ℤ) : ℝ) * u
    have hg : HasDerivAt g ((1 - (k : ℝ)) * 1) t := by
      simpa [g] using ((hasDerivAt_id t).const_mul ((1 - k : ℤ) : ℝ)).const_add (y ^ (1 - k))
    have hrpow := (Real.hasDerivAt_rpow_const (p := 1 / (1 - (k : ℝ))) (Or.inl ht.ne')).comp t hg
    have hexp : 1 / (1 - (k : ℝ)) - 1 = (k : ℝ) * (1 / (1 - (k : ℝ))) := by
      field_simp [hk_real]; ring
    have hval : (1 / (1 - (k : ℝ))) * g t ^ (1 / (1 - (k : ℝ)) - 1) * ((1 - (k : ℝ)) * 1) =
        (repairedBernoulliFlow2 k t (x, y)).2 ^ k := by
      calc
        (1 / (1 - (k : ℝ))) * g t ^ (1 / (1 - (k : ℝ)) - 1) * ((1 - (k : ℝ)) * 1)
            = ((1 - (k : ℝ)) * (1 / (1 - (k : ℝ)))) * g t ^ ((k : ℝ) * (1 / (1 - (k : ℝ)))) := by
              rw [hexp]; ring
        _ = g t ^ ((1 / (1 - (k : ℝ))) * (k : ℝ)) := by
              rw [mul_one_div_cancel hk_real, one_mul, mul_comm]
        _ = (g t ^ (1 / (1 - (k : ℝ)))) ^ (k : ℝ) := Real.rpow_mul ht.le _ _
        _ = (repairedBernoulliFlow2 k t (x, y)).2 ^ k := by
              rw [Real.rpow_intCast]; rfl
    rw [hval] at hrpow
    exact hrpow

end Erratum1

/-! ### 2. Erratum 2: Induced Abelian Lie-Algebra ODE (§2.2.1 & §6) -/

section Erratum2

/-- Diagonal `2 × 2` matrix `diag(d₁, d₂)`. -/
def diag2 (d₁ d₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![d₁, d₂]

/-- Repaired abelian Lie-algebra trajectory `Λ(t) = diag(∫₀ᵗ b₁, ∫₀ᵗ b₂)`. -/
def repairedAbelianLog (b₁ b₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diag2 (∫ s in (0 : ℝ)..t, b₁ s) (∫ s in (0 : ℝ)..t, b₂ s)

/-- Exact automorphic diagonal group trajectory `Y(t) = diag(exp ∫₀ᵗ b₁, exp ∫₀ᵗ b₂)`. -/
def exactDiagGroupSol (b₁ b₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diag2 (Real.exp (∫ s in (0 : ℝ)..t, b₁ s)) (Real.exp (∫ s in (0 : ℝ)..t, b₂ s))

private lemma diag2_eq_add_smul (d₁ d₂ : ℝ) :
    diag2 d₁ d₂ = d₁ • diag2 1 0 + d₂ • diag2 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]

private lemma hasDerivAt_diag2 {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ diag2 (a s) (b s)) (diag2 a' b') t := by
  have hfun : (fun s ↦ diag2 (a s) (b s)) = fun s ↦ a s • diag2 1 0 + b s • diag2 0 1 :=
    funext fun s ↦ diag2_eq_add_smul (a s) (b s)
  rw [hfun, diag2_eq_add_smul a' b']
  exact (ha.smul_const (diag2 1 0)).add (hb.smul_const (diag2 0 1))

/-- **Counterexample for Erratum 2**: for `b₁(t) = b₂(t) = 1`, any solution `Λ` of the printed
ODE `Λ'(t) = diag(1, 1) * Λ(t)` with `Λ(0) = 0` vanishes identically (`Λ(t) = 0`), so
`exp(Λ(t)) = I₂ ≠ diag(exp t, exp t) = Y(t)` for every `t ≠ 0`. -/
theorem erratum2_counterexample (Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hΛ0 : Λ 0 = 0)
    (hΛ_ode : ∀ t : ℝ, HasDerivAt Λ (diag2 1 1 * Λ t) t) :
    (∀ t : ℝ, NormedSpace.exp (Λ t) = 1) ∧
    (∀ t : ℝ, HasDerivAt (exactDiagGroupSol (fun _ ↦ 1) (fun _ ↦ 1))
      (diag2 1 1 * exactDiagGroupSol (fun _ ↦ 1) (fun _ ↦ 1) t) t) ∧
    (∀ {t : ℝ}, t ≠ 0 →
      NormedSpace.exp (Λ t) ≠ exactDiagGroupSol (fun _ ↦ 1) (fun _ ↦ 1) t) := by
  have hdiag1 : diag2 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
  have hΛ_zero : ∀ t : ℝ, Λ t = 0 := by
    intro t
    ext i j
    let proj : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)
    have hentry : ∀ u : ℝ, HasDerivAt (fun s ↦ Λ s i j) (Λ u i j) u := by
      intro u
      have hu := proj.hasFDerivAt.comp_hasDerivAt u (hΛ_ode u)
      dsimp only [Function.comp_def, proj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply] at hu
      rw [hdiag1, Matrix.one_mul] at hu
      exact hu
    let f : ℝ → ℝ := fun s ↦ Real.exp (-s) * Λ s i j
    have hf : ∀ u : ℝ, HasDerivAt f 0 u := by
      intro u
      have hd := (hasDerivAt_neg u).exp.fun_mul (hentry u)
      have hz : Real.exp (-u) * -1 * Λ u i j + Real.exp (-u) * Λ u i j = 0 := by ring
      simpa [f, hz] using hd
    have hconst : f t = f 0 :=
      isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
        (fun u _ ↦ (hf u).differentiableAt.differentiableWithinAt) (fun u _ ↦ (hf u).deriv)
        (Set.mem_univ t) (Set.mem_univ 0)
    have h0 : f 0 = 0 := by simp [f, hΛ0]
    rw [h0] at hconst
    exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _)
  refine ⟨fun t ↦ by rw [hΛ_zero t, NormedSpace.exp_zero], ?_, ?_⟩
  · intro t
    have hex : exactDiagGroupSol (fun _ ↦ 1) (fun _ ↦ 1) =
        fun s ↦ diag2 (Real.exp s) (Real.exp s) := by
      ext s i j; simp [exactDiagGroupSol, diag2]
    rw [hex, hdiag1, Matrix.one_mul]
    exact hasDerivAt_diag2 (Real.hasDerivAt_exp t) (Real.hasDerivAt_exp t)
  · intro t ht h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [hΛ_zero t, NormedSpace.exp_zero] at h00
    simp only [Matrix.one_apply_eq, exactDiagGroupSol, diag2, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h00
    rw [← Real.exp_zero] at h00
    exact ht (Real.exp_injective h00.symm)

/-- **Sharp repair for Erratum 2**: for any continuous `b₁, b₂ : ℝ → ℝ`, `repairedAbelianLog b₁ b₂`
solves `Λ'(t) = diag(b₁(t), b₂(t))` with `Λ(0) = 0`, and `exp(Λ(t)) = exactDiagGroupSol b₁ b₂ t`
solves `Y'(t) = diag(b₁(t), b₂(t)) * Y(t)` with `Y(0) = I₂`. -/
theorem erratum2_repair {b₁ b₂ : ℝ → ℝ} (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) :
    repairedAbelianLog b₁ b₂ 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt (repairedAbelianLog b₁ b₂) (diag2 (b₁ t) (b₂ t)) t) ∧
    (∀ t : ℝ, NormedSpace.exp (repairedAbelianLog b₁ b₂ t) = exactDiagGroupSol b₁ b₂ t) ∧
    (∀ t : ℝ, HasDerivAt (exactDiagGroupSol b₁ b₂)
      (diag2 (b₁ t) (b₂ t) * exactDiagGroupSol b₁ b₂ t) t) := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, b₁ s) (b₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hb₁.intervalIntegrable 0 t)
      (hb₁.stronglyMeasurableAtFilter _ _) hb₁.continuousAt
  have hd2 : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, b₂ s) (b₂ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hb₂.intervalIntegrable 0 t)
      (hb₂.stronglyMeasurableAtFilter _ _) hb₂.continuousAt
  have hexp : ∀ t : ℝ,
      NormedSpace.exp (repairedAbelianLog b₁ b₂ t) = exactDiagGroupSol b₁ b₂ t := by
    intro t
    rw [repairedAbelianLog, diag2, Matrix.exp_diagonal, exactDiagGroupSol, diag2]
    congr 1
    ext i
    fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  refine ⟨?_, ?_, hexp, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [repairedAbelianLog, diag2]
  · intro t
    exact hasDerivAt_diag2 (hd1 t) (hd2 t)
  · intro t
    have hprod : diag2 (b₁ t) (b₂ t) * exactDiagGroupSol b₁ b₂ t =
        diag2 (b₁ t * Real.exp (∫ s in (0 : ℝ)..t, b₁ s))
          (b₂ t * Real.exp (∫ s in (0 : ℝ)..t, b₂ s)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [exactDiagGroupSol, diag2, Matrix.mul_apply]
    rw [hprod]
    exact hasDerivAt_diag2 ((hd1 t).exp.congr_deriv (mul_comm _ _))
      ((hd2 t).exp.congr_deriv (mul_comm _ _))

end Erratum2

/-! ### 3. Erratum 3: Reused Dummy Variable in Third Magnus Term $H_2(t)$ (§3) -/

section Erratum3

private def algComm {R : Type*} [Ring R] (X Y : R) : R :=
  X * Y - Y * X

/-- Printed formula for `H₂(t)` in `\eqref{ex.magnus}`, reusing dummy variable `ξ₂` in the
nested integral (so the outer `ξ₂`-integral has constant integrand). -/
def printedMagnusH2 {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (A : ℝ → R) (t : ℝ) : R :=
  ((1 / 12 : ℝ) • ∫ ξ₁ in (0 : ℝ)..t,
    algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) (algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) (A ξ₁))) +
  ((1 / 4 : ℝ) • ∫ ξ₁ in (0 : ℝ)..t,
    algComm (∫ _ξ₂ in (0 : ℝ)..ξ₁, algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) (A ξ₁)) (A ξ₁))

/-- Repaired formula for `H₂(t)` with distinct nested integration variables `ξ₁, ξ₂, ξ₃`. -/
def repairedMagnusH2 {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (A : ℝ → R) (t : ℝ) : R :=
  ((1 / 12 : ℝ) • ∫ ξ₁ in (0 : ℝ)..t,
    algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) (algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) (A ξ₁))) +
  ((1 / 4 : ℝ) • ∫ ξ₁ in (0 : ℝ)..t,
    algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, algComm (∫ ξ₃ in (0 : ℝ)..ξ₂, A ξ₃) (A ξ₂)) (A ξ₁))

private lemma so3Witness_comm_one (s : ℝ) :
    algComm (LieGroup.magnusTerm LieGroup.so3Witness 1 s) (LieGroup.so3Witness s) =
      (s ^ 2 / 2 : ℝ) • LieGroup.so3J3 := by
  rw [LieGroup.so3Witness_magnusTerm_one, LieGroup.so3Witness_def]
  have hcalc : algComm (s • LieGroup.so3J1 + (s ^ 2 / 2) • LieGroup.so3J2)
      (LieGroup.so3J1 + s • LieGroup.so3J2) =
      (s ^ 2 / 2 : ℝ) • (LieGroup.so3J1 * LieGroup.so3J2 - LieGroup.so3J2 * LieGroup.so3J1) := by
    simp only [algComm, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    module
  rw [hcalc, LieGroup.so3J1_comm_so3J2]

private lemma so3Witness_iterated_comm (s : ℝ) :
    algComm (LieGroup.magnusTerm LieGroup.so3Witness 1 s)
      (algComm (LieGroup.magnusTerm LieGroup.so3Witness 1 s) (LieGroup.so3Witness s)) =
    ((1 / 2 : ℝ) * s ^ 3) • algComm LieGroup.so3J1 LieGroup.so3J3 +
      ((1 / 4 : ℝ) * s ^ 4) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
  rw [so3Witness_comm_one, LieGroup.so3Witness_magnusTerm_one]
  simp only [algComm, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  module

private lemma integral_so3_comm_poly (a b : ℝ) :
    (∫ s in (0 : ℝ)..(1 : ℝ),
      ((a * s ^ 3) • algComm LieGroup.so3J1 LieGroup.so3J3 +
        (b * s ^ 4) • algComm LieGroup.so3J2 LieGroup.so3J3)) =
    (a / 4) • algComm LieGroup.so3J1 LieGroup.so3J3 +
      (b / 5) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  module

private lemma so3_comm_combo_ne_zero :
    (-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
      (-1 / 60 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 ≠ 0 := by
  intro hlin
  let K : Matrix (Fin 3) (Fin 3) ℝ := LieGroup.so3J2 + (5 / 4 : ℝ) • LieGroup.so3J1
  have hKcomm : K * LieGroup.so3J3 = LieGroup.so3J3 * K := by
    have h0 : algComm K LieGroup.so3J3 = 0 := by
      have hlin' : (-60 : ℝ) • ((-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
          (-1 / 60 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3) = 0 := by rw [hlin, smul_zero]
      have hcomb : algComm K LieGroup.so3J3 =
          (-60 : ℝ) • ((-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
            (-1 / 60 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3) := by
        simp only [K, algComm, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_add, smul_smul]
        norm_num
        module
      rw [hcomb, hlin']
    exact sub_eq_zero.mp h0
  have hJ3_eq : LieGroup.so3J3 = LieGroup.so3J1 * K - K * LieGroup.so3J1 := by
    have hcalc : LieGroup.so3J1 * K - K * LieGroup.so3J1 =
        LieGroup.so3J1 * LieGroup.so3J2 - LieGroup.so3J2 * LieGroup.so3J1 := by
      simp only [K, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      module
    rw [hcalc, LieGroup.so3J1_comm_so3J2]
  have htr0 : Matrix.trace (LieGroup.so3J3 * LieGroup.so3J3) = 0 := by
    have hcyc1 : Matrix.trace (LieGroup.so3J1 * K * LieGroup.so3J3) =
        Matrix.trace (K * LieGroup.so3J1 * LieGroup.so3J3) := by
      calc
        Matrix.trace (LieGroup.so3J1 * K * LieGroup.so3J3)
            = Matrix.trace (LieGroup.so3J1 * (K * LieGroup.so3J3)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (LieGroup.so3J1 * (LieGroup.so3J3 * K)) := by rw [hKcomm]
        _ = Matrix.trace (LieGroup.so3J3 * K * LieGroup.so3J1) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (LieGroup.so3J3 * (K * LieGroup.so3J1)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (K * LieGroup.so3J1 * LieGroup.so3J3) :=
              Matrix.trace_mul_comm _ _
    calc
      Matrix.trace (LieGroup.so3J3 * LieGroup.so3J3)
          = Matrix.trace ((LieGroup.so3J1 * K - K * LieGroup.so3J1) * LieGroup.so3J3) := by
              nth_rw 1 [hJ3_eq]
      _ = Matrix.trace (LieGroup.so3J1 * K * LieGroup.so3J3) -
            Matrix.trace (K * LieGroup.so3J1 * LieGroup.so3J3) := by
          rw [sub_mul, Matrix.trace_sub]
      _ = 0 := sub_eq_zero.mpr hcyc1
  have hT1 : LieGroup.so3J1ᵀ = -LieGroup.so3J1 :=
    (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ LieGroup.so3J1).mp LieGroup.so3J1_mem_so
  have hT2 : LieGroup.so3J2ᵀ = -LieGroup.so3J2 :=
    (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ LieGroup.so3J2).mp LieGroup.so3J2_mem_so
  have hT3 : LieGroup.so3J3ᵀ = -LieGroup.so3J3 := by
    rw [← LieGroup.so3J1_comm_so3J2, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, hT1, hT2]
    noncomm_ring
  have hsum0 : ∑ i : Fin 3, ∑ j : Fin 3, LieGroup.so3J3 i j ^ 2 = 0 := by
    have htr_neg : Matrix.trace (LieGroup.so3J3 * LieGroup.so3J3) =
        -(∑ i : Fin 3, ∑ j : Fin 3, LieGroup.so3J3 i j ^ 2) := by
      have hmulT : LieGroup.so3J3 * LieGroup.so3J3 = -(LieGroup.so3J3ᵀ * LieGroup.so3J3) := by
        rw [hT3, neg_mul, neg_neg]
      rw [hmulT, Matrix.trace_neg, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [Finset.sum_comm]
    linarith
  apply LieGroup.so3J3_ne_zero
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hj

/-- **Counterexample for Erratum 3**: on the `so(3)` curve `A(t) = J₁ + t • J₂` at `t = 1`,
`printedMagnusH2 A 1 = (-1 / 48) • [J₁, J₃] + (-1 / 48) • [J₂, J₃]` whereas the true third
Magnus term is `LieGroup.magnusTerm A 3 1 = (-1 / 240) • [J₂, J₃]`, so
`printedMagnusH2 A 1 ≠ magnusTerm A 3 1`. -/
theorem erratum3_counterexample :
    printedMagnusH2 LieGroup.so3Witness 1 =
      (-1 / 48 : ℝ) • (LieGroup.so3J1 * LieGroup.so3J3 - LieGroup.so3J3 * LieGroup.so3J1) +
        (-1 / 48 : ℝ) • (LieGroup.so3J2 * LieGroup.so3J3 - LieGroup.so3J3 * LieGroup.so3J2) ∧
    LieGroup.magnusTerm LieGroup.so3Witness 3 1 =
      (-1 / 240 : ℝ) • (LieGroup.so3J2 * LieGroup.so3J3 - LieGroup.so3J3 * LieGroup.so3J2) ∧
    printedMagnusH2 LieGroup.so3Witness 1 ≠ LieGroup.magnusTerm LieGroup.so3Witness 3 1 := by
  have hterm1 : ∀ s : ℝ, (∫ ξ₂ in (0 : ℝ)..s, LieGroup.so3Witness ξ₂) =
      LieGroup.magnusTerm LieGroup.so3Witness 1 s := fun s ↦ (LieGroup.magnusTerm_one _ s).symm
  have hint1 : (∫ ξ₁ in (0 : ℝ)..(1 : ℝ),
      algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, LieGroup.so3Witness ξ₂)
        (algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, LieGroup.so3Witness ξ₂) (LieGroup.so3Witness ξ₁))) =
      (1 / 8 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
        (1 / 20 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
    simp_rw [hterm1, so3Witness_iterated_comm, integral_so3_comm_poly]; norm_num
  have hint_printed : (∫ ξ₁ in (0 : ℝ)..(1 : ℝ),
      algComm (∫ _ξ₂ in (0 : ℝ)..ξ₁,
        algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, LieGroup.so3Witness ξ₂) (LieGroup.so3Witness ξ₁))
        (LieGroup.so3Witness ξ₁)) =
      (-1 / 8 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
        (-1 / 10 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
    have hinner : ∀ ξ₁ : ℝ,
        algComm (∫ _ξ₂ in (0 : ℝ)..ξ₁,
          algComm (∫ ξ₂ in (0 : ℝ)..ξ₁, LieGroup.so3Witness ξ₂) (LieGroup.so3Witness ξ₁))
          (LieGroup.so3Witness ξ₁) =
        ((-1 / 2 : ℝ) * ξ₁ ^ 3) • algComm LieGroup.so3J1 LieGroup.so3J3 +
          ((-1 / 2 : ℝ) * ξ₁ ^ 4) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
      intro ξ₁
      rw [intervalIntegral.integral_const, sub_zero, hterm1, so3Witness_comm_one,
        LieGroup.so3Witness_def]
      simp only [algComm, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      module
    simp_rw [hinner, integral_so3_comm_poly]; norm_num
  have hp_eq : printedMagnusH2 LieGroup.so3Witness 1 =
      (-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
        (-1 / 48 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
    rw [printedMagnusH2]
    refine (congrArg₂ (fun x y ↦ (1 / 12 : ℝ) • x + (1 / 4 : ℝ) • y) hint1 hint_printed).trans ?_
    simp only [smul_add, smul_smul]; norm_num; module
  have ht_eq : LieGroup.magnusTerm LieGroup.so3Witness 3 1 =
      (-1 / 240 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
    rw [LieGroup.magnusTerm_three]
    have hint_true : ∀ s : ℝ,
        (-1 / 2 : ℝ) • algComm (LieGroup.magnusTerm LieGroup.so3Witness 2 s)
          (LieGroup.so3Witness s) +
        (1 / 12 : ℝ) • algComm (LieGroup.magnusTerm LieGroup.so3Witness 1 s)
          (algComm (LieGroup.magnusTerm LieGroup.so3Witness 1 s) (LieGroup.so3Witness s)) =
        (0 * s ^ 3) • algComm LieGroup.so3J1 LieGroup.so3J3 +
          ((-1 / 48 : ℝ) * s ^ 4) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
      intro s
      rw [so3Witness_iterated_comm, LieGroup.so3Witness_magnusTerm_two, LieGroup.so3Witness_def]
      simp only [algComm, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_add, smul_smul]
      norm_num
      module
    change (∫ s in (0 : ℝ)..(1 : ℝ),
      ((-1 / 2 : ℝ) • algComm (LieGroup.magnusTerm LieGroup.so3Witness 2 s)
          (LieGroup.so3Witness s) +
        (1 / 12 : ℝ) • algComm (LieGroup.magnusTerm LieGroup.so3Witness 1 s)
          (algComm (LieGroup.magnusTerm LieGroup.so3Witness 1 s)
            (LieGroup.so3Witness s)))) = _
    simp_rw [hint_true, integral_so3_comm_poly]; norm_num
  refine ⟨hp_eq, ht_eq, ?_⟩
  intro h
  rw [hp_eq, ht_eq] at h
  apply so3_comm_combo_ne_zero
  have hsub : (-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
      (-1 / 48 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 -
      (-1 / 240 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 = 0 := sub_eq_zero.mpr h
  calc
    (-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
        (-1 / 60 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3
        = (-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
            ((-1 / 48 : ℝ) - (-1 / 240 : ℝ)) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
          norm_num
    _ = (-1 / 48 : ℝ) • algComm LieGroup.so3J1 LieGroup.so3J3 +
          (-1 / 48 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 -
          (-1 / 240 : ℝ) • algComm LieGroup.so3J2 LieGroup.so3J3 := by
        rw [sub_smul, add_sub_assoc]
    _ = 0 := hsub

/-- **Sharp repair for Erratum 3**: for every continuous curve `A : ℝ → R` in a Banach algebra
`R` and every `t : ℝ`, `repairedMagnusH2 A t` equals `LieGroup.magnusTerm A 3 t`. -/
theorem erratum3_repair {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {A : ℝ → R} (hA : Continuous A) (t : ℝ) :
    repairedMagnusH2 A t = LieGroup.magnusTerm A 3 t := by
  have h1 : ∀ s : ℝ, (∫ ξ in (0 : ℝ)..s, A ξ) = LieGroup.magnusTerm A 1 s := fun s ↦
    (LieGroup.magnusTerm_one A s).symm
  have h2 : ∀ s : ℝ,
      (∫ ξ₂ in (0 : ℝ)..s, algComm (∫ ξ₃ in (0 : ℝ)..ξ₂, A ξ₃) (A ξ₂)) =
      (-2 : ℝ) • LieGroup.magnusTerm A 2 s := by
    intro s
    rw [LieGroup.magnusTerm_two, smul_smul, show (-2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num,
      neg_one_smul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ξ₂ _ ↦ ?_
    rw [h1]
    simp only [algComm, sub_eq_add_neg, neg_add_rev, neg_neg]
  have hc1 : Continuous (LieGroup.magnusTerm A 1) := by
    simpa only [funext (LieGroup.magnusTerm_one A)] using
      intervalIntegral.continuous_primitive (fun a b ↦ hA.intervalIntegrable a b) 0
  have hc2 : Continuous (LieGroup.magnusTerm A 2) := by
    have hinn : Continuous (fun s₁ ↦ A s₁ * LieGroup.magnusTerm A 1 s₁ -
        LieGroup.magnusTerm A 1 s₁ * A s₁) := (hA.mul hc1).sub (hc1.mul hA)
    have hc2' : Continuous (fun x ↦ (1 / 2 : ℝ) •
        ∫ s₁ in (0 : ℝ)..x, A s₁ * LieGroup.magnusTerm A 1 s₁ -
          LieGroup.magnusTerm A 1 s₁ * A s₁) :=
      continuous_const.smul
        (intervalIntegral.continuous_primitive (fun a b ↦ hinn.intervalIntegrable a b) 0)
    simpa only [funext (LieGroup.magnusTerm_two A)] using hc2'
  have hi2 : IntervalIntegrable
      (fun s ↦ (-1 / 2 : ℝ) • algComm (LieGroup.magnusTerm A 2 s) (A s)) volume 0 t :=
    ((hc2.mul hA).sub (hA.mul hc2)).const_smul (-1 / 2 : ℝ) |>.intervalIntegrable 0 t
  have hi1 : IntervalIntegrable
      (fun s ↦ (1 / 12 : ℝ) • algComm (LieGroup.magnusTerm A 1 s)
        (algComm (LieGroup.magnusTerm A 1 s) (A s))) volume 0 t := by
    have hinner : Continuous (fun s ↦ algComm (LieGroup.magnusTerm A 1 s) (A s)) :=
      (hc1.mul hA).sub (hA.mul hc1)
    exact ((hc1.mul hinner).sub (hinner.mul hc1)).const_smul (1 / 12 : ℝ) |>.intervalIntegrable 0 t
  rw [repairedMagnusH2, LieGroup.magnusTerm_three]
  simp_rw [h2, h1]
  have hterm : ∀ s : ℝ,
      algComm ((-2 : ℝ) • LieGroup.magnusTerm A 2 s) (A s) =
        (-2 : ℝ) • algComm (LieGroup.magnusTerm A 2 s) (A s) := fun s ↦ by
    simp only [algComm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; module
  simp_rw [hterm]
  have hs1 : (1 / 12 : ℝ) • ∫ ξ₁ in (0 : ℝ)..t,
      algComm (LieGroup.magnusTerm A 1 ξ₁) (algComm (LieGroup.magnusTerm A 1 ξ₁) (A ξ₁)) =
      ∫ ξ₁ in (0 : ℝ)..t, (1 / 12 : ℝ) •
        algComm (LieGroup.magnusTerm A 1 ξ₁) (algComm (LieGroup.magnusTerm A 1 ξ₁) (A ξ₁)) :=
    (intervalIntegral.integral_smul _ _).symm
  have hs2 : (1 / 4 : ℝ) • ∫ ξ₁ in (0 : ℝ)..t,
      (-2 : ℝ) • algComm (LieGroup.magnusTerm A 2 ξ₁) (A ξ₁) =
      ∫ ξ₁ in (0 : ℝ)..t, (-1 / 2 : ℝ) • algComm (LieGroup.magnusTerm A 2 ξ₁) (A ξ₁) := by
    rw [intervalIntegral.integral_smul, smul_smul, show (1 / 4 : ℝ) * (-2 : ℝ) = -1 / 2 by norm_num,
      ← intervalIntegral.integral_smul]
  refine (congrArg₂ (· + ·) hs1 hs2).trans ((intervalIntegral.integral_add hi1 hi2).symm.trans ?_)
  exact intervalIntegral.integral_congr fun s _ ↦ add_comm _ _

end Erratum3

/-! ### 4. Erratum 4: Cumulative vs. Incremental Manifold Update in Algorithm 1 (§4 & §5) -/

section Erratum4

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Printed Algorithm 1 rollout updating `Y_{k+1} = exp(Ω_k) Y_k` and then applying the cumulative
group element `Y_{k+1}` to the running state `x_{k+1} = φ(Y_{k+1}, x_k)`. -/
def printedAlgorithm1Rollout {R N : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (act : Rˣ → N → N)
    (Y₀ : Rˣ) (x₀ : N) : ℕ → Rˣ × N
  | 0 => (Y₀, x₀)
  | k + 1 =>
    let prev := printedAlgorithm1Rollout Ω t₀ h act Y₀ x₀ k
    let Y_next := TauCeti.expUnit (Ω (t₀ + (k : ℝ) * h) h) * prev.1
    (Y_next, act Y_next prev.2)

private lemma printedAlgorithm1_1d_formula (h : ℝ) (k : ℕ) :
    ((printedAlgorithm1Rollout (fun _ s ↦ s) 0 h (fun u x ↦ (u : ℝ) * x) 1 1 k).1 : ℝ) =
      Real.exp ((k : ℝ) * h) ∧
    (printedAlgorithm1Rollout (fun _ s ↦ s) 0 h (fun u x ↦ (u : ℝ) * x) 1 1 k).2 =
      Real.exp (((k * (k + 1) / 2 : ℕ) : ℝ) * h) := by
  induction k with
  | zero => simp [printedAlgorithm1Rollout]
  | succ k ih =>
    have hexpUnit : ((TauCeti.expUnit h : ℝˣ) : ℝ) = Real.exp h := by
      simp [Real.exp_eq_exp_ℝ]
    simp only [printedAlgorithm1Rollout, Units.val_mul, hexpUnit, ih.1, ih.2, ← Real.exp_add]
    refine ⟨?_, ?_⟩
    · congr 1; push_cast; ring
    · congr 1
      have hdvd : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      have hdvd' : 2 ∣ (k + 1) * (k + 1 + 1) := Nat.even_mul_succ_self (k + 1) |>.two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_div hdvd' (by norm_num)]
      push_cast; field_simp; ring

/-- **Counterexample for Erratum 4**: on the 1D linear system `dx/dt = x, x₀ = 1` (`h = 1`,
`Ω_k = h`), `printedAlgorithm1Rollout` produces `x₂ = exp 3 ≠ exp 2`, and over `N` steps of
size `h = 1 / N` (`N ≥ 2`) produces `x_N = exp ((N + 1) / 2) > exp 1` (diverging to `+∞` as
`N → ∞` rather than converging to `x(1) = exp 1`). -/
theorem erratum4_counterexample :
    (printedAlgorithm1Rollout (fun _ s ↦ s) 0 1 (fun u x ↦ (u : ℝ) * x) 1 1 2).2 = Real.exp 3 ∧
    (printedAlgorithm1Rollout (fun _ s ↦ s) 0 1 (fun u x ↦ (u : ℝ) * x) 1 1 2).2 ≠ Real.exp 2 ∧
    ∀ {N : ℕ}, 2 ≤ N →
      (printedAlgorithm1Rollout (fun _ s ↦ s) 0 (1 / (N : ℝ))
          (fun u x ↦ (u : ℝ) * x) 1 1 N).2 = Real.exp (((N : ℝ) + 1) / 2) ∧
      Real.exp 1 <
        (printedAlgorithm1Rollout (fun _ s ↦ s) 0 (1 / (N : ℝ))
          (fun u x ↦ (u : ℝ) * x) 1 1 N).2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(printedAlgorithm1_1d_formula 1 2).2]; norm_num
  · rw [(printedAlgorithm1_1d_formula 1 2).2]
    intro h
    have h32 : (3 : ℝ) = 2 := by
      have := Real.exp_injective h
      norm_num at this
    norm_num at h32
  · intro N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdvd : 2 ∣ N * (N + 1) := Nat.even_mul_succ_self N |>.two_dvd
    have heq : (printedAlgorithm1Rollout (fun _ s ↦ s) 0 (1 / (N : ℝ))
        (fun u x ↦ (u : ℝ) * x) 1 1 N).2 = Real.exp (((N : ℝ) + 1) / 2) := by
      rw [(printedAlgorithm1_1d_formula (1 / (N : ℝ)) N).2, Nat.cast_div hdvd (by norm_num)]
      congr 1; push_cast; field_simp [hN0]
    refine ⟨heq, ?_⟩
    rw [heq, Real.exp_lt_exp]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith

/-- **Sharp repair for Erratum 4**: the incremental rollout
`NumericalAnalysis.lieGroupActionRollout` (`x_{k+1} = φ(exp(Ω_k), x_k)`) satisfies
`x_k = Y_k • x₀` for every group action and recovers the exact 1D exponential solution
`x_k = exp (k * h)` (hence `x_N = exp 1` at `h = 1 / N`). -/
theorem erratum4_repair {R N : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [MulAction Rˣ N] (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (x₀ : N) (k : ℕ) :
    NumericalAnalysis.lieGroupActionRollout Ω t₀ h (· • ·) x₀ k =
      NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 k • x₀ ∧
    NumericalAnalysis.lieGroupActionRollout (fun _ s ↦ s) 0 h
        (fun u x ↦ (u : ℝ) * x) (1 : ℝ) k =
      Real.exp ((k : ℝ) * h) := by
  refine ⟨NumericalAnalysis.lieGroupActionRollout_eq_smul Ω t₀ h x₀ k, ?_⟩
  have hexpUnit : ((TauCeti.expUnit h : ℝˣ) : ℝ) = Real.exp h := by simp [Real.exp_eq_exp_ℝ]
  induction k with
  | zero => simp [NumericalAnalysis.lieGroupActionRollout_zero]
  | succ k ih =>
    rw [NumericalAnalysis.lieGroupActionRollout_succ, ih, hexpUnit, ← Real.exp_add]
    congr 1; push_cast; ring

end Erratum4

/-! ### 5. Erratum 5: Cayley--Klein Opposite Signs & $\lambda_2$ Matrix Entry (§5.1) -/

section Erratum5

/-- Second-kind Cayley--Klein group product
`exp(λ₁ M_{P₁}) * exp(λ₂ M_{P₂}) * exp(λ₃ M_{J₁₂})` with `M_α = -P_α`. -/
def ckSecondKindGroupElem (κ₁ κ₂ lam₁ lam₂ lam₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (lam₁ • (-Geometry.ckP1 κ₁)) *
    NormedSpace.exp (lam₂ • (-Geometry.ckP2 κ₁ κ₂)) *
    NormedSpace.exp (lam₃ • (-Geometry.ckJ12 κ₂))

/-- **Counterexample for Erratum 5**: for `κ₁ = 1, κ₂ = 1`:
(5a) `[-J₁₂, -P₁] = -(-P₂) ≠ -P₂` and `[-J₁₂, -P₂] = 1 • (-P₁) ≠ (-1) • (-P₁)`;
(5b) entry `(1, 0)` of `exp(1 • (-P₁))` is `-sin 1 ≠ sin 1` (contra equating with `\eqref{ce}`);
(5c) at `(λ₁, λ₂, λ₃) = (π / 2, 0, π / 2)`, entry `g_{13}` (`(0, 2)`) is `1 ≠ 0 = S₁(-0)`. -/
theorem erratum5_counterexample :
    ⁅-Geometry.ckJ12 1, -Geometry.ckP1 1⁆ ≠ -Geometry.ckP2 1 1 ∧
    ⁅-Geometry.ckJ12 1, -Geometry.ckP2 1 1⁆ ≠ (-1 : ℝ) • (-Geometry.ckP1 1) ∧
    (ckSecondKindGroupElem 1 1 1 0 0) 1 0 ≠
      (Geometry.ckExpP1Matrix 1 1 * Geometry.ckExpP2Matrix 1 1 0 *
        Geometry.ckExpJ12Matrix 1 0) 1 0 ∧
    (ckSecondKindGroupElem 1 1 (Real.pi / 2) 0 (Real.pi / 2)) 0 2 = 1 ∧
    (ckSecondKindGroupElem 1 1 (Real.pi / 2) 0 (Real.pi / 2)) 0 2 ≠
      Geometry.ckSin (1 * 1) (-0) := by
  have h5a1 : ⁅-Geometry.ckJ12 1, -Geometry.ckP1 1⁆ ≠ -Geometry.ckP2 1 1 := by
    rw [Geometry.bracket_neg_ckJ12_neg_ckP1]
    intro h
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 0) h
    simp at h20
    norm_num at h20
  have h5a2 : ⁅-Geometry.ckJ12 1, -Geometry.ckP2 1 1⁆ ≠ (-1 : ℝ) • (-Geometry.ckP1 1) := by
    rw [Geometry.bracket_neg_ckJ12_neg_ckP2]
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) h
    simp at h10
    norm_num at h10
  have h5b : (ckSecondKindGroupElem 1 1 1 0 0) 1 0 ≠
      (Geometry.ckExpP1Matrix 1 1 * Geometry.ckExpP2Matrix 1 1 0 *
        Geometry.ckExpJ12Matrix 1 0) 1 0 := by
    simp only [ckSecondKindGroupElem, smul_neg, ← neg_smul, Geometry.exp_smul_ckP1,
      Geometry.exp_smul_ckP2, Geometry.exp_smul_ckJ12, neg_zero, Matrix.mul_apply,
      Fin.sum_univ_three, Geometry.ckExpP1Matrix_apply, Geometry.ckExpP2Matrix_apply,
      Geometry.ckExpJ12Matrix_apply, Geometry.ckCos_apply_zero,
      Geometry.ckSin_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one, Real.sin_neg]
    ring_nf
    have hsin : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    linarith
  have h5c : (ckSecondKindGroupElem 1 1 (Real.pi / 2) 0 (Real.pi / 2)) 0 2 = 1 := by
    simp only [ckSecondKindGroupElem, smul_neg, ← neg_smul, Geometry.exp_smul_ckP1,
      Geometry.exp_smul_ckP2, Geometry.exp_smul_ckJ12, neg_zero, Matrix.mul_apply,
      Fin.sum_univ_three, Geometry.ckExpP1Matrix_apply, Geometry.ckExpP2Matrix_apply,
      Geometry.ckExpJ12Matrix_apply, Geometry.ckCos_of_pos zero_lt_one,
      Geometry.ckSin_of_pos zero_lt_one, Real.sqrt_one, one_mul, div_one]
    norm_num
  refine ⟨h5a1, h5a2, h5b, h5c, ?_⟩
  rw [h5c]
  simp

/-- **Sharp repair for Erratum 5**: for all `κ₁, κ₂, λ₁, λ₂, λ₃ : ℝ`, the opposite-sign
brackets satisfy `[-J₁₂, -P₁] = -(-P₂)` and `[-J₁₂, -P₂] = κ₂ • (-P₁)`, the second-kind
product equals `ckExpP1Matrix κ₁ (-λ₁) * ckExpP2Matrix κ₁ κ₂ (-λ₂) * ckExpJ12Matrix κ₂ (-λ₃)`,
its `(2, 0)` entry `g_{31}` equals `ckSin (κ₁ * κ₂) (-λ₂)` identically, and for `0 < κ₁ * κ₂`
with `|λ₂| * √(κ₁ * κ₂) ≤ π / 2`, `arcsin (-g_{31} * √(κ₁ * κ₂)) / √(κ₁ * κ₂) = λ₂`. -/
theorem erratum5_repair (κ₁ κ₂ lam₁ lam₂ lam₃ : ℝ) :
    ⁅-Geometry.ckJ12 κ₂, -Geometry.ckP1 κ₁⁆ = -(-Geometry.ckP2 κ₁ κ₂) ∧
    ⁅-Geometry.ckJ12 κ₂, -Geometry.ckP2 κ₁ κ₂⁆ = κ₂ • (-Geometry.ckP1 κ₁) ∧
    ckSecondKindGroupElem κ₁ κ₂ lam₁ lam₂ lam₃ =
      Geometry.ckExpP1Matrix κ₁ (-lam₁) * Geometry.ckExpP2Matrix κ₁ κ₂ (-lam₂) *
        Geometry.ckExpJ12Matrix κ₂ (-lam₃) ∧
    (ckSecondKindGroupElem κ₁ κ₂ lam₁ lam₂ lam₃) 2 0 = Geometry.ckSin (κ₁ * κ₂) (-lam₂) ∧
    (0 < κ₁ * κ₂ → |lam₂| * Real.sqrt (κ₁ * κ₂) ≤ Real.pi / 2 →
      Real.arcsin (-(ckSecondKindGroupElem κ₁ κ₂ lam₁ lam₂ lam₃) 2 0 *
        Real.sqrt (κ₁ * κ₂)) / Real.sqrt (κ₁ * κ₂) = lam₂) := by
  have hprod : ckSecondKindGroupElem κ₁ κ₂ lam₁ lam₂ lam₃ =
      Geometry.ckExpP1Matrix κ₁ (-lam₁) * Geometry.ckExpP2Matrix κ₁ κ₂ (-lam₂) *
        Geometry.ckExpJ12Matrix κ₂ (-lam₃) := by
    simp only [ckSecondKindGroupElem, smul_neg, ← neg_smul, Geometry.exp_smul_ckP1,
      Geometry.exp_smul_ckP2, Geometry.exp_smul_ckJ12]
  have hg31 : (ckSecondKindGroupElem κ₁ κ₂ lam₁ lam₂ lam₃) 2 0 =
      Geometry.ckSin (κ₁ * κ₂) (-lam₂) := by
    rw [hprod]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Geometry.bracket_neg_ckJ12_neg_ckP1 κ₁ κ₂,
    Geometry.bracket_neg_ckJ12_neg_ckP2 κ₁ κ₂, hprod, hg31, ?_⟩
  intro hκ hbd
  have hsq : 0 < Real.sqrt (κ₁ * κ₂) := Real.sqrt_pos.mpr hκ
  rw [hg31, Geometry.ckSin_neg, neg_neg, Geometry.ckSin_of_pos hκ,
    div_mul_cancel₀ _ hsq.ne']
  have habs : |Real.sqrt (κ₁ * κ₂) * lam₂| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hsq, mul_comm]; exact hbd
  rw [Real.arcsin_sin (abs_le.mp habs).1 (abs_le.mp habs).2, mul_div_cancel_left₀ _ hsq.ne']

end Erratum5

end

end Papers.arxiv_2308_00820
