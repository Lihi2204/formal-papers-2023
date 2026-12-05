module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01254.TwoSided

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Moment Matching of First-Order Transfer-Function Derivatives

This module formalizes Section IV-B (`main_V05arXiv_ExtendedVersion.tex`, lines 977–1061, and
Appendix H, lines 2367–2468) of `arXiv:2305.01254v3` for second-order systems with position-only
output (`C_v = 0`), establishing:

1. **Cascade Factorization of `W'(s)` (Eqs. (38a)–(38b), (39))**:
   `derivFactorL sys s = -C_p * (s^2 M + s D + K)^{-1}`,
   `derivFactorR sys s = (2 s M + D) * (s^2 M + s D + K)^{-1} * B`, and
   `deriv (fun z ↦ sys.transferFun z i j) s = (derivFactorL sys s * derivFactorR sys s) i j`
   when `sys.Cv = 0` and `s ∉ sys.poleSet`, together with `derivComplexMoment`,
   `derivMatrixMoment`, and their exact identities in terms of `sys.complexMoment (k + 1) s`.
2. **Real Cascade Interconnection & Corrected Laplace Identity (Eqs. (39)–(41))**:
   - Real ODE `derivInterconnection_hasDerivAt` (`d'(t) = S d(t) + Υ (2 M x'(t) + D x(t))` on
     `d = varpi + (S Υ M + Υ D) z + Υ M z'`).
   - Cascade Sylvester relation `IsCascadeSylvester` (`M Π_z S^2 + D Π_z S + K Π_z = 2 M Π S +
     D Π`), unique existence `existsUnique_isCascadeSylvester`, and steady-state commutator
     identity `cascade_steadyState_sylvester`.
   - Exact corrected Laplace factorization (`leftSylvester_resolvent_factor`,
     `rightSylvester_resolvent_factor`, `laplace_cascade_exact_factorization`), restoring the
     omitted `(s I - S)^{-1}` factors on `-Lᵀ C` and `B L` in
     `main_V05arXiv_ExtendedVersion.tex:2433–2462`.
3. **Theorem 5 (`lines 1028–1033`) — Moment Recovery & Jordan Counterexample**:
   - **Direct Sylvester & steady-state recovery (`derivComplexMomentsEqAtSpectrum_iff_cp_piZ_eq`,
     `cascade_steadyState_recovery`)**: under `sys.Cv = 0`,
     `sys.IsRightSecondOrderSylvester S L PiMat`, `IsCascadeSylvester sys S PiMat PiZ`, and
     `S^2 Υ M + S Υ D + Υ K = -L^* C_p`:
     - On any generalized eigenvector `v ∈ ker ((s • 1 - S)^m)`, `-(sys.Cp * PiZ) *ᵥ v` expands
       exactly in terms of `derivMatrixMoment sys k s` and `(L * (s • 1 - S)^k) *ᵥ v`, so
       under `(S, L)` observable, `-(sys.Cp * PiZ)` uniquely determines all `derivComplexMoment k
       s` at `σ(S)`.
     - The cascade forcing matrix `X := 2 Υ M Π S + Υ D Π` and steady-state matrix `D_ss := (S Υ M
       + Υ D) Π_z + Υ M Π_z S` satisfy `S D_ss - D_ss S + X = -L^* C_p Π_z` and exact Laplace
       decomposition `(s I - S)⁻¹ D_ss + (s I - S)⁻¹ X (s I - S)⁻¹ = D_ss (s I - S)⁻¹ - (s I -
       S)⁻¹ (L^* C_p Π_z) (s I - S)⁻¹`, so under **both** `(S, L)` observable **and** `(S, L^*)`
       controllable, `(S, L, L^*, X)` uniquely recovers `-(C_p Π_z)` (via cyclic trace invariance)
       and every derivative moment without needing `D_ss`.
   - **Counterexample (`erratum_thm4_jordan_counterexample`)**: constructs two
     Hurwitz-stable `Fin 1` systems sharing `S = [[0, 1], [0, 0]]`, `L = [1, 0]`, `L^* = [1, 0]ᵀ`
     (`(S, L)` observable, `(S, L^*)` **not** controllable), identical forcing `X = [[-2, 2], [0,
     0]]` and identical printed Laplace term `(s I - S)⁻¹ X (s I - S)⁻¹ ω₀` for all `s ≠ 0` and
     `ω₀`, while having unequal `D_ss`, unequal `-C_p Π_z`, and unequal second derivative `W''(0)`
     (`derivComplexMoment 1 0`: `-6 ≠ -10`), proving `(S, L)` observability alone cannot recover
     higher derivative moments from `X` / the printed Laplace expression when `S` has a Jordan
     block.
4. **Theorem 6 (`lines 1036–1061`, formalized in `FirstOrderDerivMatching`)**:
   - Corrected algebraic reduced-model Sylvester equations
     (`twoSidedReducedG_deriv_sylvester_identities`, `twoSidedReducedH_deriv_sylvester_identities`),
     SISO Hermite / simultaneous `W` and `W'` matching
     (`twoSidedReduced_matches_W_and_deriv_siso`), MIMO diagonal tangential matching
     (`twoSidedReduced_matches_W_and_deriv_mimo_diagonal`), pole-overlap counterexample
     (`erratum_thm5_pole_overlap_counterexample`), and joint `Fin 2 → Fin 1` non-vacuity witness
     (`exists_firstOrderDeriv_fin2_to_fin1_witness`).
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix ContDiff Topology

/-! ### 1. Cascade Factorization `W'(s) = W_L(s) W_R(s)` (Eq. (38)) -/

section CascadeFactorization

/-- Left derivative factor `W_L(s) = -C_p * (M s^2 + D s + K)^{-1}` (`\eqref{eq:WL}`). -/
noncomputable def derivFactorL {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) : Matrix q n 𝕜 :=
  -(sys.Cp * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹)

/-- Right derivative factor `W_R(s) = (2 M s + D) * (M s^2 + D s + K)^{-1} * B` (`\eqref{eq:WR}`).
-/
noncomputable def derivFactorR {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) : Matrix n p 𝕜 :=
  ((2 : 𝕜) • s • sys.M + sys.D) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B

theorem derivFactorL_def {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) :
    derivFactorL sys s = -(sys.Cp * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹) := by rfl

theorem derivFactorR_def {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) :
    derivFactorR sys s =
      ((2 : 𝕜) • s • sys.M + sys.D) *
        (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B := by rfl

@[simp, grind =]
theorem derivFactorL_apply {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) (i : q) (j : n) :
    derivFactorL sys s i j =
      -(sys.Cp * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹) i j := by rfl

@[simp, grind =]
theorem derivFactorR_apply {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (s : 𝕜) (i : n) (j : p) :
    derivFactorR sys s i j =
      (((2 : 𝕜) • s • sys.M + sys.D) *
        (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ * sys.B) i j := by rfl

/-- When `sys.Cv = 0` and `s ∉ sys.poleSet`, `d/dz (sys.transferFun z i j)|_{z = s}` equals
`(W_L(s) * W_R(s)) i j` (`main_V05arXiv_ExtendedVersion.tex:997–1003`). -/
theorem deriv_transferFun_eq_factorL_mul_factorR {n p q : Type*} [Fintype n] [DecidableEq n]
    {sys : SecondOrderSystem n p q ℂ} (hCv : sys.Cv = 0) {s : ℂ} (hs : s ∉ sys.poleSet)
    (i : q) (j : p) :
    deriv (fun z : ℂ ↦ sys.transferFun z i j) s =
      (derivFactorL sys s * derivFactorR sys s) i j := by
  rw [sys.deriv_transferFun_apply hs i j, hCv, smul_zero, add_zero, Matrix.zero_mul,
    zero_sub, derivFactorL_def, derivFactorR_def]
  exact congrArg (fun X : Matrix q p ℂ ↦ X i j)
    (by simp only [Matrix.neg_mul, Matrix.mul_assoc])

/-- The `k`-th moment of the derivative transfer function `W'(s)` for a complex SISO system:
`M_d(k, s₁) = ((-1)^k / k!) * (d^{k+1} / ds^{k+1} W(s))|_{s = s₁}`. -/
noncomputable def derivComplexMoment {n : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (k : ℕ) (s₁ : ℂ) : ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
    iteratedDeriv k (fun s : ℂ ↦ deriv (fun z : ℂ ↦ sys.transferFun z 0 0) s) s₁

theorem derivComplexMoment_def {n : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (k : ℕ) (s₁ : ℂ) :
    derivComplexMoment sys k s₁ =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (fun s : ℂ ↦ deriv (fun z : ℂ ↦ sys.transferFun z 0 0) s) s₁ := by rfl

@[simp, grind =]
theorem derivComplexMoment_zero {n : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (s₁ : ℂ) :
    derivComplexMoment sys 0 s₁ = deriv (fun z : ℂ ↦ sys.transferFun z 0 0) s₁ := by
  simp [derivComplexMoment_def]

/-- Exact link between `derivComplexMoment sys k s₁` and `sys.complexMoment (k + 1) s₁`:
`derivComplexMoment sys k s₁ = -(k + 1) * sys.complexMoment (k + 1) s₁`. -/
theorem derivComplexMoment_eq_neg_succ_mul_complexMoment {n : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ) (k : ℕ) (s₁ : ℂ) :
    derivComplexMoment sys k s₁ = -((k + 1 : ℕ) : ℂ) * sys.complexMoment (k + 1) s₁ := by
  rw [derivComplexMoment_def, SecondOrderSystem.complexMoment_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- Matching `derivComplexMoment sys₁ k s₁ = derivComplexMoment sys₂ k s₁` is equivalent to
matching `(k + 1)`-th moments `sys₁.complexMoment (k + 1) s₁ = sys₂.complexMoment (k + 1) s₁`. -/
theorem derivComplexMoment_eq_iff_complexMoment_succ_eq {n₁ n₂ : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ)
    (sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ) (k : ℕ) (s₁ : ℂ) :
    derivComplexMoment sys₁ k s₁ = derivComplexMoment sys₂ k s₁ ↔
      sys₁.complexMoment (k + 1) s₁ = sys₂.complexMoment (k + 1) s₁ := by
  rw [derivComplexMoment_eq_neg_succ_mul_complexMoment,
    derivComplexMoment_eq_neg_succ_mul_complexMoment]
  have hne : -((k + 1 : ℕ) : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  exact (mul_right_injective₀ hne).eq_iff

/-- Matrix derivative moment `((-1)^k / k!) * d^k/ds^k (derivFactorL sys s * derivFactorR sys s)`.
-/
noncomputable def derivMatrixMoment {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s₁ : ℂ) : Matrix q p ℂ :=
  Matrix.of fun i j ↦
    ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
      iteratedDeriv k (fun s : ℂ ↦ (derivFactorL sys s * derivFactorR sys s) i j) s₁

theorem derivMatrixMoment_def {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s₁ : ℂ) :
    derivMatrixMoment sys k s₁ =
      Matrix.of fun i j ↦
        ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (fun s : ℂ ↦ (derivFactorL sys s * derivFactorR sys s) i j) s₁ := by
  rfl

@[simp, grind =]
theorem derivMatrixMoment_apply {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℂ) (k : ℕ) (s₁ : ℂ) (i : q) (j : p) :
    derivMatrixMoment sys k s₁ i j =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (fun s : ℂ ↦ (derivFactorL sys s * derivFactorR sys s) i j) s₁ := by
  rfl

private lemma isOpen_not_mem_poleSet_deriv {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℂ) : IsOpen {s : ℂ | s ∉ sys.poleSet} := by
  have hcont : Continuous (fun s : ℂ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K s).det) := by
    rw [show (fun s : ℂ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K s).det) =
      fun s : ℂ ↦ (s ^ 2 • sys.M + s • sys.D + sys.K).det from funext fun s ↦ by
        rw [Matrix.quadPencilEval_def]]
    fun_prop
  rw [show {s : ℂ | s ∉ sys.poleSet} =
      (fun s : ℂ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K s).det) ⁻¹' {0}ᶜ by
    ext s; simp [SecondOrderSystem.mem_poleSet_iff]]
  exact isOpen_compl_singleton.preimage hcont

/-- Entrywise equality of `derivMatrixMoment` with `-(k + 1) * sys.matrixMoment (k + 1) s₁`
whenever `sys.Cv = 0` and `s₁ ∉ sys.poleSet`. -/
theorem derivMatrixMoment_apply_eq_of_cv_zero {n p q : Type*} [Fintype n] [DecidableEq n]
    {sys : SecondOrderSystem n p q ℂ} (hCv : sys.Cv = 0) (k : ℕ) {s₁ : ℂ}
    (hs₁ : s₁ ∉ sys.poleSet) (i : q) (j : p) :
    derivMatrixMoment sys k s₁ i j = -((k + 1 : ℕ) : ℂ) * sys.matrixMoment (k + 1) s₁ i j := by
  have hev : (fun s : ℂ ↦ (derivFactorL sys s * derivFactorR sys s) i j) =ᶠ[𝓝 s₁]
      (fun s : ℂ ↦ deriv (fun z : ℂ ↦ sys.transferFun z i j) s) :=
    Filter.eventually_of_mem ((isOpen_not_mem_poleSet_deriv sys).mem_nhds hs₁) fun z hz ↦
      (deriv_transferFun_eq_factorL_mul_factorR hCv hz i j).symm
  rw [derivMatrixMoment_apply, hev.iteratedDeriv_eq, SecondOrderSystem.matrixMoment_apply,
    ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

end CascadeFactorization

/-! ### 2. Real Cascade Interconnection ODE and Corrected Laplace Identities -/

section CascadeInterconnectionAndLaplace

private lemma hasDerivAt_mulVec_real {a b : Type*} [Fintype b] (A : Matrix a b ℝ)
    {f : ℝ → b → ℝ} {f' : b → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ A *ᵥ f s) (A *ᵥ f') t := by
  rw [hasDerivAt_pi] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j).const_mul (A i j)

/-- **Cascade Interconnection Differential Identity (Appendix H,
`main_V05arXiv_ExtendedVersion.tex:2367–2387`)**:
proves the exact identity
`HasDerivAt d (S *ᵥ d t + UpsMat *ᵥ (2 • (M *ᵥ x' t) + D *ᵥ x t)) t`
for `d = varpi + (S * UpsMat * M + UpsMat * D) *ᵥ z + (UpsMat * M) *ᵥ z'`,
using `M z'' + D z' + K z = 2 M x' + D x` and `S^2 Υ M + S Υ D + Υ K = -Lᵀ C_p`. -/
theorem derivInterconnection_hasDerivAt {n q ν : Type*} [Fintype n] [Fintype q]
    [Fintype ν] [DecidableEq ν] {p : Type*}
    {sys : SecondOrderSystem n p q ℝ} {S : Matrix ν ν ℝ} {L : Matrix q ν ℝ}
    {UpsMat : Matrix ν n ℝ}
    (hSylv : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lᵀ * sys.Cp))
    {x x' z z' z'' : ℝ → n → ℝ} (hz_ode : ∀ t, sys.M *ᵥ z'' t + sys.D *ᵥ z' t +
      sys.K *ᵥ z t = (2 : ℝ) • (sys.M *ᵥ x' t) + sys.D *ᵥ x t)
    {varpi : ℝ → ν → ℝ}
    (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : ∀ t, HasDerivAt z' (z'' t) t)
    (hvarpi : ∀ t, HasDerivAt varpi (S *ᵥ varpi t + Lᵀ *ᵥ (-(sys.Cp *ᵥ z t))) t)
    (t : ℝ) :
    let d : ℝ → ν → ℝ := fun s ↦
      varpi s + (S * UpsMat * sys.M + UpsMat * sys.D) *ᵥ z s + (UpsMat * sys.M) *ᵥ z' s
    HasDerivAt d
      (S *ᵥ d t + UpsMat *ᵥ ((2 : ℝ) • (sys.M *ᵥ x' t) + sys.D *ᵥ x t)) t := by
  dsimp only
  have h1 : HasDerivAt (fun s ↦ (S * UpsMat * sys.M + UpsMat * sys.D) *ᵥ z s)
      ((S * UpsMat * sys.M + UpsMat * sys.D) *ᵥ z' t) t := hasDerivAt_mulVec_real _ (hz t)
  have h2 : HasDerivAt (fun s ↦ (UpsMat * sys.M) *ᵥ z' s)
      ((UpsMat * sys.M) *ᵥ z'' t) t := hasDerivAt_mulVec_real _ (hz' t)
  refine ((hvarpi t).add h1 |>.add h2).congr_deriv ?_
  have hUz := congrArg (UpsMat *ᵥ ·) (hz_ode t)
  have hUK := congrArg (· *ᵥ z t) hSylv
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at hUz
  have hL : Lᵀ *ᵥ (-(sys.Cp *ᵥ z t)) = -(Lᵀ * sys.Cp) *ᵥ z t := by
    rw [Matrix.mulVec_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  have hid : -(Lᵀ * sys.Cp) *ᵥ z t - (UpsMat * sys.K) *ᵥ z t =
      (S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D) *ᵥ z t := by
    rw [← hUK]; simp only [Matrix.add_mulVec]; abel
  have htmp : (UpsMat * sys.M) *ᵥ z'' t + (UpsMat * sys.D) *ᵥ z' t =
      (2 : ℝ) • ((UpsMat * sys.M) *ᵥ x' t) + (UpsMat * sys.D) *ᵥ x t -
        (UpsMat * sys.K) *ᵥ z t := eq_sub_of_add_eq hUz
  rw [hL, Matrix.add_mulVec]
  have hstep1 : S *ᵥ varpi t + -(Lᵀ * sys.Cp) *ᵥ z t +
        ((S * UpsMat * sys.M) *ᵥ z' t + (UpsMat * sys.D) *ᵥ z' t) + (UpsMat * sys.M) *ᵥ z'' t =
      S *ᵥ varpi t + (-(Lᵀ * sys.Cp) *ᵥ z t - (UpsMat * sys.K) *ᵥ z t) +
        (S * UpsMat * sys.M) *ᵥ z' t +
        ((2 : ℝ) • ((UpsMat * sys.M) *ᵥ x' t) + (UpsMat * sys.D) *ᵥ x t) := by
    calc S *ᵥ varpi t + -(Lᵀ * sys.Cp) *ᵥ z t +
          ((S * UpsMat * sys.M) *ᵥ z' t + (UpsMat * sys.D) *ᵥ z' t) + (UpsMat * sys.M) *ᵥ z'' t
        = S *ᵥ varpi t + -(Lᵀ * sys.Cp) *ᵥ z t + (S * UpsMat * sys.M) *ᵥ z' t +
            ((UpsMat * sys.M) *ᵥ z'' t + (UpsMat * sys.D) *ᵥ z' t) := by abel
      _ = S *ᵥ varpi t + -(Lᵀ * sys.Cp) *ᵥ z t + (S * UpsMat * sys.M) *ᵥ z' t +
            ((2 : ℝ) • ((UpsMat * sys.M) *ᵥ x' t) + (UpsMat * sys.D) *ᵥ x t -
              (UpsMat * sys.K) *ᵥ z t) := by rw [htmp]
      _ = S *ᵥ varpi t + (-(Lᵀ * sys.Cp) *ᵥ z t - (UpsMat * sys.K) *ᵥ z t) +
            (S * UpsMat * sys.M) *ᵥ z' t +
            ((2 : ℝ) • ((UpsMat * sys.M) *ᵥ x' t) + (UpsMat * sys.D) *ᵥ x t) := by abel
  rw [hstep1, hid, sq, Matrix.add_mulVec]
  simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- **Cascade Sylvester equation (Appendix H, `main_V05arXiv_ExtendedVersion.tex:2367–2468`)**:
`PiZ` satisfies
`M * PiZ * S^2 + D * PiZ * S + K * PiZ = 2 * M * PiMat * S + D * PiMat`, matching the forcing
`2 M x' + D x` on the invariant manifold `x = PiMat *ᵥ ω`, `z = PiZ *ᵥ ω`. -/
def IsCascadeSylvester {n p q ν 𝕜 : Type*} [Fintype n] [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜)
    (PiMat PiZ : Matrix n ν 𝕜) : Prop :=
  sys.M * PiZ * S ^ 2 + sys.D * PiZ * S + sys.K * PiZ =
    (2 : 𝕜) • (sys.M * PiMat * S) + sys.D * PiMat

theorem isCascadeSylvester_def {n p q ν 𝕜 : Type*} [Fintype n] [Fintype ν] [DecidableEq ν]
    [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜)
    (PiMat PiZ : Matrix n ν 𝕜) :
    IsCascadeSylvester sys S PiMat PiZ =
      (sys.M * PiZ * S ^ 2 + sys.D * PiZ * S + sys.K * PiZ =
        (2 : 𝕜) • (sys.M * PiMat * S) + sys.D * PiMat) := by rfl

@[simp, grind =]
theorem isCascadeSylvester_iff {n p q ν 𝕜 : Type*} [Fintype n] [Fintype ν] [DecidableEq ν]
    [CommRing 𝕜] {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜}
    {PiMat PiZ : Matrix n ν 𝕜} :
    IsCascadeSylvester sys S PiMat PiZ ↔
      sys.M * PiZ * S ^ 2 + sys.D * PiZ * S + sys.K * PiZ =
        (2 : 𝕜) • (sys.M * PiMat * S) + sys.D * PiMat := by rfl

/-- Unique existence of the cascade Sylvester solution `PiZ` over `ℂ` whenever
`Disjoint (matrixSpectrum S) sys.poleSet`. -/
theorem existsUnique_isCascadeSylvester {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℂ) (S : Matrix ν ν ℂ)
    (PiMat : Matrix n ν ℂ) (hdisj : Disjoint (matrixSpectrum S) sys.poleSet) :
    ∃! PiZ : Matrix n ν ℂ, IsCascadeSylvester sys S PiMat PiZ := by
  let sysEff : SecondOrderSystem n n q ℂ :=
    { M := sys.M, D := sys.D, K := sys.K, B := 1, Cp := sys.Cp, Cv := sys.Cv }
  have hpole : sysEff.poleSet = sys.poleSet := by
    ext s; simp only [SecondOrderSystem.mem_poleSet_iff, sysEff]
  have hex := existsUnique_rightSecondOrderSylvester sysEff S
    ((2 : ℂ) • (sys.M * PiMat * S) + sys.D * PiMat) (hpole ▸ hdisj)
  simpa only [SecondOrderSystem.isRightSecondOrderSylvester_iff, isCascadeSylvester_iff,
    Matrix.one_mul, sysEff] using hex

/-- **Steady-state cascade commutator identity**: if
`S^2 * UpsMat * M + S * UpsMat * D + UpsMat * K = -(Lstar * Cp)` and
`IsCascadeSylvester sys S PiMat PiZ`, then setting
`D_ss := (S * UpsMat * M + UpsMat * D) * PiZ + UpsMat * M * PiZ * S`, we have
`S * D_ss - D_ss * S + (2 * UpsMat * M * PiMat * S + UpsMat * D * PiMat) = -(Lstar * Cp * PiZ)`. -/
theorem cascade_steadyState_sylvester {n p q ν 𝕜 : Type*} [Fintype n] [Fintype q]
    [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {Lstar : Matrix ν q 𝕜}
    {PiMat PiZ : Matrix n ν 𝕜} {UpsMat : Matrix ν n 𝕜}
    (hSylvL : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hCasc : IsCascadeSylvester sys S PiMat PiZ) :
    let D_ss := (S * UpsMat * sys.M + UpsMat * sys.D) * PiZ + UpsMat * sys.M * PiZ * S
    S * D_ss - D_ss * S + ((2 : 𝕜) • (UpsMat * sys.M * PiMat * S) + UpsMat * sys.D * PiMat) =
      -(Lstar * sys.Cp * PiZ) := by
  have h1 := congrArg (· * PiZ) hSylvL
  have h2 := congrArg (UpsMat * ·) (isCascadeSylvester_iff.mp hCasc)
  dsimp only
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc, sq] at h1 h2 ⊢
  calc S * (S * (UpsMat * (sys.M * PiZ))) + S * (UpsMat * (sys.D * PiZ)) +
          S * (UpsMat * (sys.M * (PiZ * S))) -
        (S * (UpsMat * (sys.M * (PiZ * S))) + UpsMat * (sys.D * (PiZ * S)) +
          UpsMat * (sys.M * (PiZ * (S * S)))) +
        ((2 : 𝕜) • (UpsMat * (sys.M * (PiMat * S))) + UpsMat * (sys.D * PiMat))
      = S * (S * (UpsMat * (sys.M * PiZ))) + S * (UpsMat * (sys.D * PiZ)) -
          (UpsMat * (sys.D * (PiZ * S)) + UpsMat * (sys.M * (PiZ * (S * S)))) +
          (UpsMat * (sys.M * (PiZ * (S * S))) + UpsMat * (sys.D * (PiZ * S)) +
            UpsMat * (sys.K * PiZ)) := by rw [h2]; abel
    _ = S * (S * (UpsMat * (sys.M * PiZ))) + S * (UpsMat * (sys.D * PiZ)) +
          UpsMat * (sys.K * PiZ) := by abel
    _ = -(Lstar * (sys.Cp * PiZ)) := by rw [h1, Matrix.neg_mul, Matrix.mul_assoc]

/-- **Corrected left-Sylvester resolvent factorization (Appendix H,
`main_V05arXiv_ExtendedVersion.tex:2431–2439`)**:
restores the omitted `(s • 1 - S)⁻¹` factor on `Lstar * Cp`. -/
theorem leftSylvester_resolvent_factor {n p q ν 𝕜 : Type*} [Fintype n] [Fintype q]
    [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {Lstar : Matrix ν q 𝕜}
    {UpsMat : Matrix ν n 𝕜}
    (hSylv : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    {s : 𝕜} (hs : IsUnit (s • (1 : Matrix ν ν 𝕜) - S)) :
    (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ * UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s =
      (s • (1 : Matrix ν ν 𝕜) + S) * UpsMat * sys.M + UpsMat * sys.D -
        (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ * (Lstar * sys.Cp) := by
  have hsdet := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have hUK : UpsMat * sys.K = -(Lstar * sys.Cp) - S ^ 2 * UpsMat * sys.M - S * UpsMat * sys.D := by
    rw [← hSylv]; abel
  have hdiff : (s ^ 2 • (1 : Matrix ν ν 𝕜) - S ^ 2) =
      (s • (1 : Matrix ν ν 𝕜) - S) * (s • (1 : Matrix ν ν 𝕜) + S) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sq]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hfac : UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s =
      (s • (1 : Matrix ν ν 𝕜) - S) *
        ((s • (1 : Matrix ν ν 𝕜) + S) * UpsMat * sys.M + UpsMat * sys.D) - Lstar * sys.Cp := by
    rw [Matrix.quadPencilEval_def, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, hUK]
    calc s ^ 2 • (UpsMat * sys.M) + s • (UpsMat * sys.D) +
          (-(Lstar * sys.Cp) - S ^ 2 * UpsMat * sys.M - S * UpsMat * sys.D)
        = (s ^ 2 • (1 : Matrix ν ν 𝕜) - S ^ 2) * (UpsMat * sys.M) +
            (s • (1 : Matrix ν ν 𝕜) - S) * (UpsMat * sys.D) - Lstar * sys.Cp := by
          simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = (s • (1 : Matrix ν ν 𝕜) - S) *
            ((s • (1 : Matrix ν ν 𝕜) + S) * UpsMat * sys.M + UpsMat * sys.D) - Lstar * sys.Cp := by
          rw [hdiff]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  calc (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ * UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s
      = (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ *
          (UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s) := by
        rw [Matrix.mul_assoc]
    _ = (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ *
          ((s • (1 : Matrix ν ν 𝕜) - S) *
            ((s • (1 : Matrix ν ν 𝕜) + S) * UpsMat * sys.M + UpsMat * sys.D) -
            Lstar * sys.Cp) := by rw [hfac]
    _ = (s • (1 : Matrix ν ν 𝕜) + S) * UpsMat * sys.M + UpsMat * sys.D -
          (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ * (Lstar * sys.Cp) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsdet, Matrix.one_mul]

/-- **Corrected right-Sylvester resolvent factorization (Appendix H,
`main_V05arXiv_ExtendedVersion.tex:2441–2449`)**:
restores the omitted `(s • 1 - S)⁻¹` factor on `B * L`. -/
theorem rightSylvester_resolvent_factor {n p q ν 𝕜 : Type*} [Fintype n] [Fintype p]
    [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜}
    {PiMat : Matrix n ν 𝕜} (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    {s : 𝕜} (hs : IsUnit (s • (1 : Matrix ν ν 𝕜) - S)) :
    Matrix.quadPencilEval sys.M sys.D sys.K s * PiMat * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ =
      sys.M * PiMat * (s • (1 : Matrix ν ν 𝕜) + S) + sys.D * PiMat +
        sys.B * L * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ := by
  have hsdet := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have hK : sys.K * PiMat = sys.B * L - sys.M * PiMat * S ^ 2 - sys.D * PiMat * S := by
    rw [← SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylv]; abel
  have hdiff : (s ^ 2 • (1 : Matrix ν ν 𝕜) - S ^ 2) =
      (s • (1 : Matrix ν ν 𝕜) + S) * (s • (1 : Matrix ν ν 𝕜) - S) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sq]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hfac : Matrix.quadPencilEval sys.M sys.D sys.K s * PiMat =
      (sys.M * PiMat * (s • (1 : Matrix ν ν 𝕜) + S) + sys.D * PiMat) *
        (s • (1 : Matrix ν ν 𝕜) - S) + sys.B * L := by
    rw [Matrix.quadPencilEval_def, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, hK]
    calc s ^ 2 • (sys.M * PiMat) + s • (sys.D * PiMat) +
          (sys.B * L - sys.M * PiMat * S ^ 2 - sys.D * PiMat * S)
        = (sys.M * PiMat) * (s ^ 2 • (1 : Matrix ν ν 𝕜) - S ^ 2) +
            (sys.D * PiMat) * (s • (1 : Matrix ν ν 𝕜) - S) + sys.B * L := by
          simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = (sys.M * PiMat * (s • (1 : Matrix ν ν 𝕜) + S) + sys.D * PiMat) *
            (s • (1 : Matrix ν ν 𝕜) - S) + sys.B * L := by
          rw [hdiff]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  calc Matrix.quadPencilEval sys.M sys.D sys.K s * PiMat * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹
      = ((sys.M * PiMat * (s • (1 : Matrix ν ν 𝕜) + S) + sys.D * PiMat) *
            (s • (1 : Matrix ν ν 𝕜) - S) + sys.B * L) * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ := by
        rw [hfac]
    _ = sys.M * PiMat * (s • (1 : Matrix ν ν 𝕜) + S) + sys.D * PiMat +
          sys.B * L * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ := by
        rw [Matrix.add_mul, Matrix.mul_assoc _ (s • (1 : Matrix ν ν 𝕜) - S),
          Matrix.mul_nonsing_inv _ hsdet, Matrix.mul_one]

/-- **Exact Laplace Factorization for Appendix H (`main_V05arXiv_ExtendedVersion.tex:2425–2461`)**:
combining `leftSylvester_resolvent_factor` and `rightSylvester_resolvent_factor`,
for any regular point `s ∉ σ(S) ∪ sys.poleSet`, `(s I - S)⁻¹ * (2 Υ M Π S + Υ D Π) * (s I - S)⁻¹`
separates cleanly into the double-pole term `(s I - S)⁻¹ * L_star * W'(s) * L * (s I - S)⁻¹` plus
three simpler terms with at most simple poles at `σ(S)`. -/
theorem laplace_cascade_exact_factorization {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ}
    {Lstar : Matrix ν q ℂ} {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    {s : ℂ} (hs : s ∉ sys.poleSet) (hsS : IsUnit (s • (1 : Matrix ν ν ℂ) - S)) :
    let Rs := (s • (1 : Matrix ν ν ℂ) - S)⁻¹
    let QsInv := (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹
    let A_s := ((s • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D)
    let B_s := (sys.M * PiMat * (s • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat)
    Rs * UpsMat * ((2 : ℂ) • s • sys.M + sys.D) * PiMat * Rs =
      Rs * Lstar * (derivFactorL sys s * derivFactorR sys s) * L * Rs +
        A_s * QsInv * ((2 : ℂ) • s • sys.M + sys.D) * QsInv * B_s +
        A_s * QsInv * ((2 : ℂ) • s • sys.M + sys.D) * QsInv * (sys.B * L * Rs) -
        Rs * (Lstar * sys.Cp) * QsInv * ((2 : ℂ) • s • sys.M + sys.D) * QsInv * B_s := by
  intro Rs QsInv A_s B_s
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs)
  have hL := leftSylvester_resolvent_factor hSylvL hsS
  have hR := rightSylvester_resolvent_factor hSylvR hsS
  change Rs * UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s = A_s - Rs * (Lstar * sys.Cp) at hL
  change Matrix.quadPencilEval sys.M sys.D sys.K s * PiMat * Rs = B_s + sys.B * L * Rs at hR
  have hM : Rs * UpsMat * ((2 : ℂ) • s • sys.M + sys.D) * PiMat * Rs =
      (Rs * UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s) * QsInv *
        ((2 : ℂ) • s • sys.M + sys.D) * QsInv *
        (Matrix.quadPencilEval sys.M sys.D sys.K s * PiMat * Rs) := by
    have hl1 : Rs * UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s * QsInv =
        Rs * UpsMat := by
      rw [Matrix.mul_assoc _ (Matrix.quadPencilEval sys.M sys.D sys.K s) QsInv,
        Matrix.mul_nonsing_inv _ hQdet, Matrix.mul_one]
    have hr1 : QsInv * ((Matrix.quadPencilEval sys.M sys.D sys.K s) * PiMat * Rs) =
        PiMat * Rs := by
      rw [Matrix.mul_assoc (Matrix.quadPencilEval sys.M sys.D sys.K s),
        ← Matrix.mul_assoc QsInv (Matrix.quadPencilEval sys.M sys.D sys.K s),
        Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mul]
    calc Rs * UpsMat * ((2 : ℂ) • s • sys.M + sys.D) * PiMat * Rs
        = (Rs * UpsMat) * ((2 : ℂ) • s • sys.M + sys.D) * (PiMat * Rs) := by
          simp only [Matrix.mul_assoc]
      _ = (Rs * UpsMat * Matrix.quadPencilEval sys.M sys.D sys.K s * QsInv) *
            ((2 : ℂ) • s • sys.M + sys.D) *
            (QsInv * (Matrix.quadPencilEval sys.M sys.D sys.K s * PiMat * Rs)) := by
          rw [hl1, hr1]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hM, hL, hR]
  have hW : derivFactorL sys s * derivFactorR sys s =
      -(sys.Cp * QsInv * ((2 : ℂ) • s • sys.M + sys.D) * QsInv * sys.B) := by
    rw [derivFactorL_def, derivFactorR_def, Matrix.neg_mul]; simp only [Matrix.mul_assoc]; rfl
  rw [hW, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

end CascadeInterconnectionAndLaplace

/-! ### 3. Theorem 5 (`main_V05arXiv_ExtendedVersion.tex:1028–1033`) — Moment Recovery & Witness -/

section Theorem4CascadeRecovery

private noncomputable def scaledQuadResDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (M D K : Matrix n n ℂ) (k : ℕ) (s : ℂ) : Matrix n n ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) • quadResolventDeriv M D K k s

private lemma scaledQuadResDeriv_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M D K : Matrix n n ℂ) (s : ℂ) :
    scaledQuadResDeriv M D K 0 s = (Matrix.quadPencilEval M D K s)⁻¹ := by
  simp [scaledQuadResDeriv]

private lemma scaledQuadResDeriv_one {n : Type*} [Fintype n] [DecidableEq n]
    (M D K : Matrix n n ℂ) {s : ℂ} (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    scaledQuadResDeriv M D K 1 s =
      (Matrix.quadPencilEval M D K s)⁻¹ * ((2 : ℂ) • s • M + D) *
        (Matrix.quadPencilEval M D K s)⁻¹ := by
  simp [scaledQuadResDeriv, quadResolventDeriv_one M D K hs]

private lemma scaledQuadResDeriv_left_rec {n : Type*} [Fintype n] [DecidableEq n]
    (M D K : Matrix n n ℂ) (m : ℕ) {s : ℂ} (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    Matrix.quadPencilEval M D K s * scaledQuadResDeriv M D K (m + 2) s =
      ((2 : ℂ) • s • M + D) * scaledQuadResDeriv M D K (m + 1) s -
        M * scaledQuadResDeriv M D K m s := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have hrec := quadResolventDeriv_left_rec M D K (k := m + 2) (by omega) hs
  rw [show (m + 2) - 1 = m + 1 by omega, show (m + 2) - 2 = m by omega] at hrec
  have hmul := congrArg (Matrix.quadPencilEval M D K s * ·) hrec
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
    Matrix.one_mul] at hmul
  have hfac1 : ((-1 : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ)) * (-((m + 2 : ℕ) : ℂ)) =
      ((-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) := by
    have : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ]; field_simp
  have hfac2 : ((-1 : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ)) *
      ((((m + 2) * (m + 1) : ℕ) / 2 : ℂ)) * (2 : ℂ) = ((-1 : ℂ) ^ m / (m.factorial : ℂ)) := by
    have : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, pow_succ, pow_succ]; field_simp
  dsimp [scaledQuadResDeriv]
  rw [Matrix.mul_smul, hmul, smul_sub, smul_smul, hfac1, smul_mul_assoc (2 : ℂ) M, smul_smul,
    smul_smul, smul_smul, hfac2, Matrix.mul_smul, Matrix.mul_smul]

private lemma mulVec_sum_range_deriv {a b : Type*} [Fintype b] (A : Matrix a b ℂ)
    (f : ℕ → b → ℂ) (t : ℕ) :
    A *ᵥ (∑ k ∈ Finset.range t, f k) = ∑ k ∈ Finset.range t, A *ᵥ f k := by
  induction t with
  | zero => simp
  | succ t iht => rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.mulVec_add, iht]

private lemma piMat_mulVec_of_pow_eq_zero {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat) {s : ℂ} (hs : s ∉ sys.poleSet) :
    ∀ (j : ℕ) (w : ν → ℂ), ((s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ w = 0 →
      PiMat *ᵥ w = ∑ k ∈ Finset.range j,
        (scaledQuadResDeriv sys.M sys.D sys.K k s * sys.B) *ᵥ
          ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ w) := by
  have hQ := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  let Qs := Matrix.quadPencilEval sys.M sys.D sys.K s
  let N : Matrix ν ν ℂ := s • (1 : Matrix ν ν ℂ) - S
  let R : ℕ → Matrix n n ℂ := fun k ↦ scaledQuadResDeriv sys.M sys.D sys.K k s
  have hS : S = s • (1 : Matrix ν ν ℂ) - N := by dsimp [N]; abel
  have hS2 : S ^ 2 = s ^ 2 • (1 : Matrix ν ν ℂ) - (2 : ℂ) • s • N + N ^ 2 := by
    dsimp only [N]
    rw [sq (s • (1 : Matrix ν ν ℂ) - S), Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← sq S]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPi_id : Qs * PiMat =
      sys.B * L + ((2 : ℂ) • s • sys.M + sys.D) * PiMat * N - sys.M * PiMat * N ^ 2 := by
    have h0 := SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylv
    rw [hS2, hS] at h0; dsimp [Qs]; rw [Matrix.quadPencilEval_def, ← h0]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; ring
  intro j; induction j using Nat.strongRecOn with
  | ind j ih =>
    intro w hw; rcases j with _ | j
    · rw [show w = 0 by simpa using hw, Matrix.mulVec_zero, Finset.range_zero, Finset.sum_empty]
    · have hNw_pow : (N ^ j) *ᵥ (N *ᵥ w) = 0 := by rwa [Matrix.mulVec_mulVec, ← pow_succ]
      have h1 := ih j (Nat.lt_succ_self j) (N *ᵥ w) hNw_pow
      have hstep_vec : Qs *ᵥ (PiMat *ᵥ w) = sys.B *ᵥ (L *ᵥ w) +
          ((2 : ℂ) • s • sys.M + sys.D) *ᵥ (PiMat *ᵥ (N *ᵥ w)) -
          sys.M *ᵥ (PiMat *ᵥ ((N ^ 2) *ᵥ w)) := by
        simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] using
          congrArg (· *ᵥ w) hPi_id
      have hNw_shift : ∀ k : ℕ, (L * N ^ k) *ᵥ (N *ᵥ w) = (L * N ^ (k + 1)) *ᵥ w := fun k ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
      have hmul_sum : Qs *ᵥ (PiMat *ᵥ w) =
          Qs *ᵥ (∑ k ∈ Finset.range (j + 1), (R k * sys.B) *ᵥ ((L * N ^ k) *ᵥ w)) := by
        rw [mulVec_sum_range_deriv, Finset.sum_range_succ']
        have hterm0 : Qs *ᵥ ((R 0 * sys.B) *ᵥ ((L * N ^ 0) *ᵥ w)) = sys.B *ᵥ (L *ᵥ w) := by
          rw [pow_zero, Matrix.mul_one, Matrix.mulVec_mulVec (L *ᵥ w), ← Matrix.mul_assoc,
            show R 0 = Qs⁻¹ from scaledQuadResDeriv_zero _ _ _ s, Matrix.mul_nonsing_inv _ hQdet,
            Matrix.one_mul]
        cases j with
        | zero =>
          have hN1 : N *ᵥ w = 0 := by simpa using hw
          have hN2 : (N ^ 2) *ᵥ w = 0 := by
            rw [sq, ← Matrix.mulVec_mulVec, hN1, Matrix.mulVec_zero]
          rw [hstep_vec, hN1, hN2, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
            add_zero, sub_zero, Finset.range_zero, Finset.sum_empty, zero_add, hterm0]
        | succ j' =>
          have hN2_pow : (N ^ j') *ᵥ ((N ^ 2) *ᵥ w) = 0 := by rwa [Matrix.mulVec_mulVec, ← pow_add]
          have h2 : PiMat *ᵥ ((N ^ 2) *ᵥ w) =
              ∑ k ∈ Finset.range j', (R k * sys.B) *ᵥ ((L * N ^ (k + 2)) *ᵥ w) := by
            rw [ih j' (by omega) ((N ^ 2) *ᵥ w) hN2_pow]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_add]
          rw [hstep_vec, h1, h2, mulVec_sum_range_deriv, mulVec_sum_range_deriv,
            Finset.sum_range_succ', Finset.sum_range_succ']
          have hterm1 : Qs *ᵥ ((R 1 * sys.B) *ᵥ ((L * N ^ 1) *ᵥ w)) =
              ((2 : ℂ) • s • sys.M + sys.D) *ᵥ ((R 0 * sys.B) *ᵥ ((L * N ^ 0) *ᵥ (N *ᵥ w))) := by
            rw [hNw_shift 0, Matrix.mulVec_mulVec ((L * N ^ 1) *ᵥ w) Qs,
              show (0 + 1 : ℕ) = 1 from rfl,
              Matrix.mulVec_mulVec ((L * N ^ 1) *ᵥ w) ((2 : ℂ) • s • sys.M + sys.D)]
            congr 1
            rw [show R 1 = Qs⁻¹ * ((2 : ℂ) • s • sys.M + sys.D) * Qs⁻¹ from
                scaledQuadResDeriv_one _ _ _ hQ,
              show R 0 = Qs⁻¹ from scaledQuadResDeriv_zero _ _ _ s,
              ← Matrix.mul_assoc Qs (Qs⁻¹ * ((2 : ℂ) • s • sys.M + sys.D) * Qs⁻¹) sys.B,
              ← Matrix.mul_assoc Qs (Qs⁻¹ * ((2 : ℂ) • s • sys.M + sys.D)) Qs⁻¹,
              ← Matrix.mul_assoc Qs Qs⁻¹, Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mul,
              Matrix.mul_assoc]
          have hrest : (∑ x ∈ Finset.range j', Qs *ᵥ ((R (x + 2) * sys.B) *ᵥ
                ((L * N ^ (x + 2)) *ᵥ w))) =
              (∑ x ∈ Finset.range j', ((2 : ℂ) • s • sys.M + sys.D) *ᵥ
                ((R (x + 1) * sys.B) *ᵥ ((L * N ^ (x + 1)) *ᵥ (N *ᵥ w)))) -
              (∑ x ∈ Finset.range j', sys.M *ᵥ ((R x * sys.B) *ᵥ ((L * N ^ (x + 2)) *ᵥ w))) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hNw_shift (x + 1), Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w),
              Matrix.mulVec_mulVec ((L * N ^ (x + 1 + 1)) *ᵥ w),
              Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w), ← Matrix.sub_mulVec]; congr 1
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
            exact congrArg (· * sys.B) (scaledQuadResDeriv_left_rec sys.M sys.D sys.K x hQ)
          rw [hterm0, hterm1, hrest]; abel
      calc PiMat *ᵥ w = (Qs⁻¹ * Qs) *ᵥ (PiMat *ᵥ w) := by
            rw [Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]
        _ = ∑ k ∈ Finset.range (j + 1), (R k * sys.B) *ᵥ ((L * N ^ k) *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec, hmul_sum, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]

private lemma neg_cp_scaledQuadResDeriv_eq_derivMatrixMoment {n p q : Type*} [Fintype n]
    [DecidableEq n] {sys : SecondOrderSystem n p q ℂ} (hCv : sys.Cv = 0) (k : ℕ) {s : ℂ}
    (hs : s ∉ sys.poleSet) :
    -(sys.Cp * (((k + 1 : ℕ) : ℂ) • scaledQuadResDeriv sys.M sys.D sys.K (k + 1) s) *
      sys.B) = derivMatrixMoment sys k s := by
  have hQ := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
  have hcd : ∀ r c : n,
      ContDiffAt ℂ ⊤ (fun z : ℂ ↦ (Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ r c) s :=
    fun _ _ ↦ contDiffAt_quadPencil_inv_apply sys.M sys.D sys.K hQ _ _
  ext i j
  rw [derivMatrixMoment_apply_eq_of_cv_zero hCv k hs i j, SecondOrderSystem.matrixMoment_apply]
  have htf_eq : (fun z : ℂ ↦ sys.transferFun z i j) =
      fun z : ℂ ↦ ∑ r : n, ∑ c : n,
        sys.Cp i r * ((Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ r c * sys.B c j) := by
    ext z; simp only [SecondOrderSystem.transferFun_apply, hCv, smul_zero, add_zero,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [htf_eq, iteratedDeriv_fun_sum fun r _ ↦ ContDiffAt.sum fun c _ ↦
    contDiffAt_const.mul ((hcd r c).of_le le_top |>.mul contDiffAt_const)]
  have hterm : ∀ r : n,
      iteratedDeriv (k + 1) (fun z : ℂ ↦ ∑ c : n,
          sys.Cp i r * ((Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ r c * sys.B c j)) s =
        ∑ c : n, sys.Cp i r * (quadResolventDeriv sys.M sys.D sys.K (k + 1) s r c * sys.B c j) :=
    fun r ↦ by
      rw [iteratedDeriv_fun_sum fun c _ ↦
        contDiffAt_const.mul ((hcd r c).of_le le_top |>.mul contDiffAt_const)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field, ← quadResolventDeriv_apply]
  simp_rw [hterm]
  simp only [Matrix.neg_apply, Matrix.mul_apply, scaledQuadResDeriv, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma piZ_mulVec_of_pow_eq_zero_aux {n p ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν]
    (Qs M1 M : Matrix n n ℂ) (B : Matrix n p ℂ) (N : Matrix ν ν ℂ) (L : Matrix p ν ℂ)
    (PiMat PiZ : Matrix n ν ℂ) (R : ℕ → Matrix n n ℂ)
    (hQdet : IsUnit Qs.det)
    (hR0 : R 0 = Qs⁻¹)
    (hR1 : R 1 = Qs⁻¹ * M1 * Qs⁻¹)
    (hRrec : ∀ m : ℕ, Qs * R (m + 2) = M1 * R (m + 1) - M * R m)
    (hPiZ_id : Qs * PiZ = M1 * PiMat - (2 : ℂ) • (M * PiMat * N) + M1 * PiZ * N - M * PiZ * N ^ 2)
    (hPi_eq : ∀ (j : ℕ) (w : ν → ℂ), (N ^ j) *ᵥ w = 0 →
      PiMat *ᵥ w = ∑ k ∈ Finset.range j, (R k * B) *ᵥ ((L * N ^ k) *ᵥ w)) :
    ∀ (j : ℕ) (w : ν → ℂ), (N ^ j) *ᵥ w = 0 →
      PiZ *ᵥ w = ∑ k ∈ Finset.range j,
        (((k + 1 : ℕ) : ℂ) • (R (k + 1) * B)) *ᵥ ((L * N ^ k) *ᵥ w) := by
  intro j; induction j using Nat.strongRecOn with
  | ind j ih =>
    intro w hw; rcases j with _ | j
    · rw [show w = 0 by simpa using hw, Matrix.mulVec_zero, Finset.range_zero, Finset.sum_empty]
    · have hNw_pow : (N ^ j) *ᵥ (N *ᵥ w) = 0 := by rwa [Matrix.mulVec_mulVec, ← pow_succ]
      have hPi_w := hPi_eq (j + 1) w hw
      have hPi_Nw := hPi_eq j (N *ᵥ w) hNw_pow
      have hZ_Nw := ih j (Nat.lt_succ_self j) (N *ᵥ w) hNw_pow
      have hNw_shift : ∀ k : ℕ, (L * N ^ k) *ᵥ (N *ᵥ w) = (L * N ^ (k + 1)) *ᵥ w := fun k ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
      have hstep_vec : Qs *ᵥ (PiZ *ᵥ w) = M1 *ᵥ (PiMat *ᵥ w) -
          (2 : ℂ) • (M *ᵥ (PiMat *ᵥ (N *ᵥ w))) +
          M1 *ᵥ (PiZ *ᵥ (N *ᵥ w)) - M *ᵥ (PiZ *ᵥ ((N ^ 2) *ᵥ w)) := by
        have := congrArg (· *ᵥ w) hPiZ_id
        simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec] using this
      have hmul_sum : Qs *ᵥ (PiZ *ᵥ w) =
          Qs *ᵥ (∑ k ∈ Finset.range (j + 1),
            (((k + 1 : ℕ) : ℂ) • (R (k + 1) * B)) *ᵥ ((L * N ^ k) *ᵥ w)) := by
        rw [mulVec_sum_range_deriv, Finset.sum_range_succ']
        have hterm0 : Qs *ᵥ ((R 1 * B) *ᵥ ((L * N ^ 0) *ᵥ w)) =
            M1 *ᵥ ((R 0 * B) *ᵥ ((L * N ^ 0) *ᵥ w)) := by
          rw [Matrix.mulVec_mulVec ((L * N ^ 0) *ᵥ w) Qs,
            Matrix.mulVec_mulVec ((L * N ^ 0) *ᵥ w) M1]
          congr 1
          rw [hR1, hR0, ← Matrix.mul_assoc Qs (Qs⁻¹ * M1 * Qs⁻¹) B,
            ← Matrix.mul_assoc Qs (Qs⁻¹ * M1) Qs⁻¹, ← Matrix.mul_assoc Qs Qs⁻¹,
            Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mul, Matrix.mul_assoc]
        cases j with
        | zero =>
          have hN1 : N *ᵥ w = 0 := by simpa using hw
          have hN2 : (N ^ 2) *ᵥ w = 0 := by
            rw [sq, ← Matrix.mulVec_mulVec, hN1, Matrix.mulVec_zero]
          rw [hstep_vec, hPi_w, hN1, hN2]
          simp only [Matrix.mulVec_zero, smul_zero, sub_zero, add_zero, Finset.range_zero,
            Finset.sum_empty, zero_add]
          rw [Finset.sum_range_one, Nat.cast_one, one_smul, hterm0]
        | succ j' =>
          have hN2_pow : (N ^ j') *ᵥ ((N ^ 2) *ᵥ w) = 0 := by
            rwa [Matrix.mulVec_mulVec, ← pow_add]
          have hZ_N2 : PiZ *ᵥ ((N ^ 2) *ᵥ w) =
              ∑ k ∈ Finset.range j',
                (((k + 1 : ℕ) : ℂ) • (R (k + 1) * B)) *ᵥ ((L * N ^ (k + 2)) *ᵥ w) := by
            rw [ih j' (by omega) ((N ^ 2) *ᵥ w) hN2_pow]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_add]
          have hPi_w' : M1 *ᵥ (PiMat *ᵥ w) =
              M1 *ᵥ ((R 0 * B) *ᵥ ((L * N ^ 0) *ᵥ w)) +
                M1 *ᵥ ((R 1 * B) *ᵥ ((L * N ^ 1) *ᵥ w)) +
                ∑ k ∈ Finset.range j',
                  M1 *ᵥ ((R (k + 2) * B) *ᵥ ((L * N ^ (k + 2)) *ᵥ w)) := by
            rw [hPi_w, mulVec_sum_range_deriv, Finset.sum_range_succ', Finset.sum_range_succ',
              add_assoc, add_comm (M1 *ᵥ _)]
            abel
          have hPi_Nw' : (2 : ℂ) • (M *ᵥ (PiMat *ᵥ (N *ᵥ w))) =
              (2 : ℂ) • (M *ᵥ ((R 0 * B) *ᵥ ((L * N ^ 1) *ᵥ w))) +
                ∑ k ∈ Finset.range j',
                  (2 : ℂ) • (M *ᵥ ((R (k + 1) * B) *ᵥ ((L * N ^ (k + 2)) *ᵥ w))) := by
            rw [hPi_Nw, mulVec_sum_range_deriv, Finset.sum_range_succ', smul_add, add_comm,
              Finset.smul_sum, hNw_shift 0, show 0 + 1 = 1 from rfl]
            refine congrArg ((2 : ℂ) • (M *ᵥ ((R 0 * B) *ᵥ ((L * N ^ 1) *ᵥ w))) + ·) ?_
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hNw_shift (k + 1)]
          have hZ_Nw' : M1 *ᵥ (PiZ *ᵥ (N *ᵥ w)) =
              M1 *ᵥ ((R 1 * B) *ᵥ ((L * N ^ 1) *ᵥ w)) +
                ∑ k ∈ Finset.range j',
                  M1 *ᵥ ((((k + 2 : ℕ) : ℂ) • (R (k + 2) * B)) *ᵥ
                    ((L * N ^ (k + 2)) *ᵥ w)) := by
            rw [hZ_Nw, mulVec_sum_range_deriv, Finset.sum_range_succ', add_comm,
              show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one, one_smul, hNw_shift 0,
              show 0 + 1 = 1 from rfl]
            refine congrArg (M1 *ᵥ ((R 1 * B) *ᵥ ((L * N ^ 1) *ᵥ w)) + ·) ?_
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hNw_shift (k + 1)]
          have hZ_N2' : M *ᵥ (PiZ *ᵥ ((N ^ 2) *ᵥ w)) =
              ∑ k ∈ Finset.range j',
                M *ᵥ ((((k + 1 : ℕ) : ℂ) • (R (k + 1) * B)) *ᵥ
                  ((L * N ^ (k + 2)) *ᵥ w)) := by
            rw [hZ_N2, mulVec_sum_range_deriv]
          have hterm1 : Qs *ᵥ ((((1 + 1 : ℕ) : ℂ) • (R 2 * B)) *ᵥ ((L * N ^ 1) *ᵥ w)) =
              M1 *ᵥ ((R 1 * B) *ᵥ ((L * N ^ 1) *ᵥ w)) -
                (2 : ℂ) • (M *ᵥ ((R 0 * B) *ᵥ ((L * N ^ 1) *ᵥ w))) +
                M1 *ᵥ ((R 1 * B) *ᵥ ((L * N ^ 1) *ᵥ w)) := by
            have hrec2 := congrArg (· * B) (hRrec 0)
            simp only [Matrix.sub_mul, Matrix.mul_assoc] at hrec2
            rw [Matrix.mulVec_mulVec ((L * N ^ 1) *ᵥ w) Qs,
              Matrix.mulVec_mulVec ((L * N ^ 1) *ᵥ w) M1,
              Matrix.mulVec_mulVec ((L * N ^ 1) *ᵥ w) M]
            have hLhs : Qs * ((2 : ℂ) • (R 2 * B)) =
                M1 * (R 1 * B) - (2 : ℂ) • (M * (R 0 * B)) + M1 * (R 1 * B) := by
              rw [Matrix.mul_smul, hrec2]; simp only [two_smul]; abel
            have hsm : (2 : ℂ) • ((M * (R 0 * B)) *ᵥ ((L * N ^ 1) *ᵥ w)) =
                ((2 : ℂ) • (M * (R 0 * B))) *ᵥ ((L * N ^ 1) *ᵥ w) := by
              rw [Matrix.smul_mulVec]
            rw [hsm, ← Matrix.sub_mulVec, ← Matrix.add_mulVec]
            change (Qs * (((1 + 1 : ℕ) : ℂ) • (R 2 * B))) *ᵥ ((L * N ^ 1) *ᵥ w) = _
            rw [show ((1 + 1 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hLhs]
          have hrest : (∑ x ∈ Finset.range j',
              Qs *ᵥ ((((x + 2 + 1 : ℕ) : ℂ) • (R (x + 2 + 1) * B)) *ᵥ
                ((L * N ^ (x + 2)) *ᵥ w))) =
              (∑ x ∈ Finset.range j', M1 *ᵥ ((R (x + 2) * B) *ᵥ ((L * N ^ (x + 2)) *ᵥ w))) -
              (∑ x ∈ Finset.range j',
                (2 : ℂ) • (M *ᵥ ((R (x + 1) * B) *ᵥ ((L * N ^ (x + 2)) *ᵥ w)))) +
              (∑ x ∈ Finset.range j',
                M1 *ᵥ ((((x + 2 : ℕ) : ℂ) • (R (x + 2) * B)) *ᵥ ((L * N ^ (x + 2)) *ᵥ w))) -
              (∑ x ∈ Finset.range j',
                M *ᵥ ((((x + 1 : ℕ) : ℂ) • (R (x + 1) * B)) *ᵥ
                  ((L * N ^ (x + 2)) *ᵥ w))) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hrec := congrArg (· * B) (hRrec (x + 1))
            simp only [Matrix.sub_mul, Matrix.mul_assoc] at hrec
            have hLx : Qs * (((x + 2 + 1 : ℕ) : ℂ) • (R (x + 2 + 1) * B)) =
                M1 * (R (x + 2) * B) - (2 : ℂ) • (M * (R (x + 1) * B)) +
                  M1 * (((x + 2 : ℕ) : ℂ) • (R (x + 2) * B)) -
                  M * (((x + 1 : ℕ) : ℂ) • (R (x + 1) * B)) := by
              rw [Matrix.mul_smul, show x + 2 + 1 = (x + 1) + 2 from rfl, hrec,
                Matrix.mul_smul M1 ((x + 2 : ℕ) : ℂ), Matrix.mul_smul M ((x + 1 : ℕ) : ℂ),
                smul_sub]
              push_cast; simp only [add_smul, one_smul, two_smul]; abel
            have hLxw := congrArg (· *ᵥ ((L * N ^ (x + 2)) *ᵥ w)) hLx
            simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec] at hLxw
            rw [← Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w) Qs,
              ← Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w) M1,
              ← Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w) M,
              ← Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w) M1,
              ← Matrix.mulVec_mulVec ((L * N ^ (x + 2)) *ᵥ w) M] at hLxw
            exact hLxw
          have hsum_split : ∑ k ∈ Finset.range (j' + 1),
              Qs *ᵥ ((((k + 1 + 1 : ℕ) : ℂ) • (R (k + 1 + 1) * B)) *ᵥ
                ((L * N ^ (k + 1)) *ᵥ w)) =
              Qs *ᵥ ((((1 + 1 : ℕ) : ℂ) • (R 2 * B)) *ᵥ ((L * N ^ 1) *ᵥ w)) +
              ∑ x ∈ Finset.range j',
                Qs *ᵥ ((((x + 2 + 1 : ℕ) : ℂ) • (R (x + 2 + 1) * B)) *ᵥ
                  ((L * N ^ (x + 2)) *ᵥ w)) := by
            rw [Finset.sum_range_succ', add_comm]
          have hzero_term : Qs *ᵥ ((((0 + 1 : ℕ) : ℂ) • (R (0 + 1) * B)) *ᵥ ((L * N ^ 0) *ᵥ w)) =
              M1 *ᵥ ((R 0 * B) *ᵥ ((L * N ^ 0) *ᵥ w)) := by
            rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one, one_smul, hterm0]
          rw [hstep_vec, hPi_w', hPi_Nw', hZ_Nw', hZ_N2', hsum_split, hzero_term, hterm1, hrest]
          exact (fun t0 t1 m0 s1 s2 s3 s4 : n → ℂ ↦ by
            abel : ∀ t0 t1 m0 s1 s2 s3 s4 : n → ℂ,
              t0 + t1 + s1 - (m0 + s2) + (t1 + s3) - s4 =
                (t1 - m0 + t1) + (s1 - s2 + s3 - s4) + t0) _ _ _ _ _ _ _
      calc PiZ *ᵥ w = (Qs⁻¹ * Qs) *ᵥ (PiZ *ᵥ w) := by
            rw [Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]
        _ = ∑ k ∈ Finset.range (j + 1),
              (((k + 1 : ℕ) : ℂ) • (R (k + 1) * B)) *ᵥ ((L * N ^ k) *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec, hmul_sum, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]

/-- Generalized-eigenvector cascade expansion of `-(sys.Cp * PiZ)`:
whenever `sys.IsRightSecondOrderSylvester S L PiMat`, `IsCascadeSylvester sys S PiMat PiZ`,
`s ∉ sys.poleSet`, and `((s • 1 - S) ^ m) *ᵥ v = 0`, we have
`-(sys.Cp * PiZ) *ᵥ v = ∑ k ∈ range m, derivMatrixMoment sys k s *ᵥ ((L * (s • 1 - S)^k) *ᵥ v)`
when `sys.Cv = 0`. -/
theorem mulVec_neg_cp_piZ_of_pow_eq_zero {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat PiZ : Matrix n ν ℂ}
    (hCv : sys.Cv = 0) (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    (hCasc : IsCascadeSylvester sys S PiMat PiZ) {s : ℂ} (hs : s ∉ sys.poleSet)
    {m : ℕ} {v : ν → ℂ} (hv : ((s • (1 : Matrix ν ν ℂ) - S) ^ m) *ᵥ v = 0) :
    -(sys.Cp * PiZ) *ᵥ v =
      ∑ k ∈ Finset.range m,
        derivMatrixMoment sys k s *ᵥ ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) := by
  have hQ := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  let Qs := Matrix.quadPencilEval sys.M sys.D sys.K s
  let M1 := (2 : ℂ) • s • sys.M + sys.D
  let N : Matrix ν ν ℂ := s • (1 : Matrix ν ν ℂ) - S
  let R : ℕ → Matrix n n ℂ := fun k ↦ scaledQuadResDeriv sys.M sys.D sys.K k s
  have hS : S = s • (1 : Matrix ν ν ℂ) - N := by dsimp [N]; abel
  have hS2 : S ^ 2 = s ^ 2 • (1 : Matrix ν ν ℂ) - (2 : ℂ) • s • N + N ^ 2 := by
    dsimp only [N]
    rw [sq (s • (1 : Matrix ν ν ℂ) - S), Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← sq S]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPiZ_id : Qs * PiZ = M1 * PiMat - (2 : ℂ) • (sys.M * PiMat * N) +
      M1 * PiZ * N - sys.M * PiZ * N ^ 2 := by
    have h0 := isCascadeSylvester_iff.mp hCasc
    have hsub : Qs * PiZ -
        (M1 * PiMat - (2 : ℂ) • (sys.M * PiMat * N) + M1 * PiZ * N - sys.M * PiZ * N ^ 2) =
        (sys.M * PiZ * S ^ 2 + sys.D * PiZ * S + sys.K * PiZ) -
          ((2 : ℂ) • (sys.M * PiMat * S) + sys.D * PiMat) := by
      rw [hS2, hS]; dsimp [Qs, M1]; rw [Matrix.quadPencilEval_def]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]; ring
    rw [h0, sub_self] at hsub; exact sub_eq_zero.mp hsub
  have hkeyZ := piZ_mulVec_of_pow_eq_zero_aux Qs M1 sys.M sys.B N L PiMat PiZ R hQdet
    (scaledQuadResDeriv_zero sys.M sys.D sys.K s)
    (scaledQuadResDeriv_one sys.M sys.D sys.K hQ)
    (fun k ↦ scaledQuadResDeriv_left_rec sys.M sys.D sys.K k hQ)
    hPiZ_id (fun j w hw ↦ piMat_mulVec_of_pow_eq_zero hSylv hs j w hw) m v hv
  calc (-(sys.Cp * PiZ)) *ᵥ v = -(sys.Cp *ᵥ (PiZ *ᵥ v)) := by
        rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    _ = -∑ k ∈ Finset.range m,
          sys.Cp *ᵥ ((((k + 1 : ℕ) : ℂ) • (R (k + 1) * sys.B)) *ᵥ ((L * N ^ k) *ᵥ v)) := by
        rw [hkeyZ, mulVec_sum_range_deriv]
    _ = ∑ k ∈ Finset.range m, derivMatrixMoment sys k s *ᵥ ((L * N ^ k) *ᵥ v) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [R]
        rw [← neg_cp_scaledQuadResDeriv_eq_derivMatrixMoment hCv k hs, Matrix.neg_mulVec,
          Matrix.mulVec_mulVec ((L * N ^ k) *ᵥ v) sys.Cp]
        congr 2
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- SISO specialization of `mulVec_neg_cp_piZ_of_pow_eq_zero`:
`(-(sys.Cp * PiZ) *ᵥ v) 0` equals
`∑ k ∈ range m, derivComplexMoment sys k s * ((L * (s • 1 - S)^k) *ᵥ v) 0`. -/
theorem mulVec_neg_cp_piZ_siso_of_pow_eq_zero {n ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {PiMat PiZ : Matrix n ν ℂ}
    (hCv : sys.Cv = 0) (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    (hCasc : IsCascadeSylvester sys S PiMat PiZ) {s : ℂ} (hs : s ∉ sys.poleSet)
    {m : ℕ} {v : ν → ℂ} (hv : ((s • (1 : Matrix ν ν ℂ) - S) ^ m) *ᵥ v = 0) :
    ((-(sys.Cp * PiZ)) *ᵥ v) 0 =
      ∑ k ∈ Finset.range m,
        derivComplexMoment sys k s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) 0 := by
  rw [congrFun (mulVec_neg_cp_piZ_of_pow_eq_zero hCv hSylv hCasc hs hv) 0, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h00 : derivMatrixMoment sys k s 0 0 = derivComplexMoment sys k s := by
    rw [derivMatrixMoment_apply_eq_of_cv_zero hCv k hs 0 0,
      derivComplexMoment_eq_neg_succ_mul_complexMoment,
      SecondOrderSystem.matrixMoment_apply_zero_zero]
  rw [← h00]; simp [Matrix.mulVec, dotProduct]

open Polynomial in
private lemma smul_one_sub_pow_deriv {ν : Type*} [Fintype ν] [DecidableEq ν] (S : Matrix ν ν ℂ)
    (s : ℂ) (r : ℕ) :
    (s • (1 : Matrix ν ν ℂ) - S) ^ r = (-1 : ℂ) ^ r • Polynomial.aeval S ((X - C s) ^ r) := by
  rw [show s • (1 : Matrix ν ν ℂ) - S = (-1 : ℂ) • (S - s • (1 : Matrix ν ν ℂ)) by ext i j; simp,
    smul_pow, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]

open Polynomial in
private lemma pow_rootMult_mulVec_eq_zero_deriv {ν : Type*} [Fintype ν] [DecidableEq ν]
    {S : Matrix ν ν ℂ} {s : ℂ} {v : ν → ℂ} (hv : v ∈ Module.End.maxGenEigenspace S.toLin' s) :
    ((s • (1 : Matrix ν ν ℂ) - S) ^ (S.charpoly.rootMultiplicity s)) *ᵥ v = 0 := by
  obtain ⟨r, hr⟩ := (Module.End.mem_maxGenEigenspace S.toLin' s v).mp hv
  have hr_mat : ((S - s • (1 : Matrix ν ν ℂ)) ^ r) *ᵥ v = 0 := by
    rwa [show S.toLin' - s • (1 : Module.End ℂ (ν → ℂ)) = (S - s • (1 : Matrix ν ν ℂ)).toLin' by
      ext x i; simp, ← Matrix.toLin'_pow, Matrix.toLin'_apply] at hr
  let m := S.charpoly.rootMultiplicity s
  obtain ⟨g, hg_eq, hg_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd S.charpoly S.charpoly_monic.ne_zero s
  obtain ⟨a, b, hab⟩ := ((Irreducible.coprime_iff_not_dvd (Polynomial.irreducible_X_sub_C s)).mpr
    hg_ndvd).pow_left
  have hbez : a * (X - C s) ^ m * (X - C s) ^ r + b * S.charpoly = (X - C s) ^ m := by
    calc a * (X - C s) ^ m * (X - C s) ^ r + b * S.charpoly
        = (a * (X - C s) ^ r + b * g) * (X - C s) ^ m := by rw [hg_eq]; ring
      _ = (X - C s) ^ m := by rw [hab, one_mul]
  have haev := congrArg (fun p : ℂ[X] ↦ (Polynomial.aeval S p) *ᵥ v) hbez
  have haev_r : Polynomial.aeval S ((X - C s) ^ r) = (S - s • (1 : Matrix ν ν ℂ)) ^ r := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [map_add, map_mul, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, add_zero, haev_r,
    ← Matrix.mulVec_mulVec, hr_mat, Matrix.mulVec_zero] at haev
  rw [smul_one_sub_pow_deriv, Matrix.smul_mulVec, ← haev, smul_zero]

open Polynomial in
private lemma exists_jordan_vec_deriv {ν : Type*} [Fintype ν] [DecidableEq ν]
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} (hobs : Matrix.IsObservable S L)
    {s : ℂ} {k : ℕ} (hk : k < S.charpoly.rootMultiplicity s) :
    ∃ v : ν → ℂ, ((s • (1 : Matrix ν ν ℂ) - S) ^ (k + 1)) *ᵥ v = 0 ∧
      ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) 0 ≠ 0 := by
  have hmin := isNonderogatory_of_isObservable_siso hobs
  obtain ⟨g, hg_eq, _⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd S.charpoly S.charpoly_monic.ne_zero s
  let p₀ : ℂ[X] := (X - C s) ^ (S.charpoly.rootMultiplicity s - (k + 1)) * g
  let q₀ : ℂ[X] := (X - C s) ^ k * p₀
  have hq_mul : (X - C s) * q₀ = S.charpoly := by
    dsimp [q₀, p₀]; rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add,
      show k + 1 + (S.charpoly.rootMultiplicity s - (k + 1)) = S.charpoly.rootMultiplicity s by
        omega, ← hg_eq]
  have hq_ne : q₀ ≠ 0 := fun h0 ↦ S.charpoly_monic.ne_zero (by rw [← hq_mul, h0, mul_zero])
  have hdeg_lt : q₀.natDegree < (minpoly ℂ S).natDegree := by
    rw [hmin, ← hq_mul, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero s) hq_ne,
      Polynomial.natDegree_X_sub_C]; omega
  have haev_ne : Polynomial.aeval S q₀ ≠ 0 := fun haev0 ↦
    not_le_of_gt hdeg_lt (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ S haev0) hq_ne)
  obtain ⟨j, hj⟩ : ∃ j : ν, (Polynomial.aeval S q₀) *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hall; push Not at hall; apply haev_ne
    ext i j; simpa [Matrix.mulVec_single] using congrFun (hall j) i
  let v : ν → ℂ := (Polynomial.aeval S p₀) *ᵥ Pi.single j 1
  have hv_k : ((s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v =
      (-1 : ℂ) ^ k • ((Polynomial.aeval S q₀) *ᵥ Pi.single j 1) := by
    dsimp [v, q₀]; rw [smul_one_sub_pow_deriv, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← map_mul]
  have hv_succ : ((s • (1 : Matrix ν ν ℂ) - S) ^ (k + 1)) *ᵥ v = 0 := by
    have h1 : (X - C s) ^ (k + 1) * p₀ = S.charpoly := by rw [pow_succ', mul_assoc]; exact hq_mul
    dsimp [v]; rw [smul_one_sub_pow_deriv, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← map_mul, h1,
      Matrix.aeval_self_charpoly, Matrix.zero_mulVec, smul_zero]
  refine ⟨v, hv_succ, fun h0 ↦ ?_⟩
  let w : ν → ℂ := ((s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v
  have hw_ne : w ≠ 0 := by
    dsimp [w]; rw [hv_k]; exact smul_ne_zero (pow_ne_zero k (by norm_num)) hj
  have hSw : S *ᵥ w = s • w := by
    have hNw : (s • (1 : Matrix ν ν ℂ) - S) *ᵥ w = 0 := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, ← pow_succ', hv_succ]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hNw
    exact hNw.symm
  apply Matrix.isObservable_iff_pbh.mp hobs s w hw_ne hSw
  ext r; rw [Fin.eq_zero r, Pi.zero_apply, Matrix.mulVec_mulVec]; exact h0

/-- **One-to-one relation between `derivComplexMoment` at `σ(S)` and `-(sys.Cp * PiZ)`**:
for two SISO systems with `Cv = 0` sharing observable `(S, L)` with `Disjoint (matrixSpectrum S)
sys.poleSet`, `sys₁` and `sys₂` match all derivative moments `derivComplexMoment` up to
`S.charpoly.rootMultiplicity s` at every `s ∈ matrixSpectrum S` if and only if
`-(sys₁.Cp * PiZ₁) = -(sys₂.Cp * PiZ₂)`. -/
theorem derivComplexMomentsEqAtSpectrum_iff_cp_piZ_eq {n₁ n₂ ν : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype ν] [DecidableEq ν]
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ}
    {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ}
    {Pi₁ PiZ₁ : Matrix n₁ ν ℂ} {Pi₂ PiZ₂ : Matrix n₂ ν ℂ}
    (hCv₁ : sys₁.Cv = 0) (hCv₂ : sys₂.Cv = 0)
    (hobs : Matrix.IsObservable S L)
    (hdisj₁ : Disjoint (matrixSpectrum S) sys₁.poleSet)
    (hdisj₂ : Disjoint (matrixSpectrum S) sys₂.poleSet)
    (hSylv₁ : sys₁.IsRightSecondOrderSylvester S L Pi₁)
    (hSylv₂ : sys₂.IsRightSecondOrderSylvester S L Pi₂)
    (hCasc₁ : IsCascadeSylvester sys₁ S Pi₁ PiZ₁)
    (hCasc₂ : IsCascadeSylvester sys₂ S Pi₂ PiZ₂) :
    (∀ s ∈ matrixSpectrum S, ∀ k < S.charpoly.rootMultiplicity s,
        derivComplexMoment sys₁ k s = derivComplexMoment sys₂ k s) ↔
      -(sys₁.Cp * PiZ₁) = -(sys₂.Cp * PiZ₂) := by
  constructor
  · intro hmom
    let Diff := (-(sys₁.Cp * PiZ₁)) - (-(sys₂.Cp * PiZ₂))
    have hD_ker : ⊤ ≤ LinearMap.ker Diff.mulVecLin := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top S.toLin']
      refine iSup_le fun s v hv ↦ ?_
      have hv0 := pow_rootMult_mulVec_eq_zero_deriv hv
      by_cases hs : s ∈ matrixSpectrum S
      · ext r; rw [Fin.eq_zero r]
        simp only [Diff, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply,
          sub_eq_zero]
        rw [mulVec_neg_cp_piZ_siso_of_pow_eq_zero hCv₁ hSylv₁ hCasc₁
            (Set.disjoint_left.mp hdisj₁ hs) hv0,
          mulVec_neg_cp_piZ_siso_of_pow_eq_zero hCv₂ hSylv₂ hCasc₂
            (Set.disjoint_left.mp hdisj₂ hs) hv0]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hmom s hs k (Finset.mem_range.mp hk)]
      · rw [Polynomial.rootMultiplicity_eq_zero (mt mem_matrixSpectrum_iff_isRoot_charpoly.mpr hs),
          pow_zero, Matrix.one_mulVec] at hv0; rw [hv0]; exact zero_mem _
    ext r j; rw [Fin.eq_zero r]
    have hDj : Diff 0 j = 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
        congrFun (hD_ker (Submodule.mem_top : Pi.single j 1 ∈ ⊤)) 0
    exact sub_eq_zero.mp (by simpa only [Diff, Matrix.sub_apply] using hDj)
  · intro heq s hs k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨v, hv_zero, hv_Lne⟩ := exists_jordan_vec_deriv hobs hk
      have hsum : ∑ j ∈ Finset.range (k + 1),
          derivComplexMoment sys₁ j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 =
        ∑ j ∈ Finset.range (k + 1),
          derivComplexMoment sys₂ j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 := by
        rw [← mulVec_neg_cp_piZ_siso_of_pow_eq_zero hCv₁ hSylv₁ hCasc₁
            (Set.disjoint_left.mp hdisj₁ hs) hv_zero,
          ← mulVec_neg_cp_piZ_siso_of_pow_eq_zero hCv₂ hSylv₂ hCasc₂
            (Set.disjoint_left.mp hdisj₂ hs) hv_zero, heq]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, show
        ∑ j ∈ Finset.range k,
          derivComplexMoment sys₁ j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 =
        ∑ j ∈ Finset.range k,
          derivComplexMoment sys₂ j s * ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) 0 from
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk := Finset.mem_range.mp hj; rw [ih j hjk (hjk.trans hk)]] at hsum
      exact mul_right_cancel₀ hv_Lne (add_left_cancel hsum)

/-- **Cascade steady-state moment recovery (Repaired Theorem 5,
`main_V05arXiv_ExtendedVersion.tex:1028–1033`, Appendix H)**:
for SISO `sys₁, sys₂` with `Cv = 0` sharing `(S, L, Lstar)` where `(S, L)` is **observable**
and `(S, Lstar)` is **controllable**:
1. Any `D_ss` solving `S * D_ss - D_ss * S + X = -(Lstar * Cp_PiZ)` gives exact Laplace identity
   `(s I - S)⁻¹ * D_ss + (s I - S)⁻¹ * X * (s I - S)⁻¹ = D_ss * (s I - S)⁻¹ -
     (s I - S)⁻¹ * (Lstar * Cp_PiZ) * (s I - S)⁻¹`.
2. Knowing `X := 2 * UpsMat * M * PiMat * S + UpsMat * D * PiMat` alone uniquely determines
   `-(Cp * PiZ)` (via `(S, Lstar)` controllability and cyclic trace invariance on `S * ΔD - ΔD *
   S`), and therefore uniquely recovers all `derivComplexMoment k s` on `σ(S)`.
3. For general Jordan blocks, `(S, Lstar)` controllability is **strictly necessary** when only `X`
   is observed (shown in `erratum_thm4_jordan_counterexample`). -/
theorem cascade_steadyState_recovery {n₁ n₂ ν : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype ν] [DecidableEq ν]
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ}
    {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {Lstar : Matrix ν (Fin 1) ℂ}
    {Pi₁ PiZ₁ : Matrix n₁ ν ℂ} {Pi₂ PiZ₂ : Matrix n₂ ν ℂ}
    {Ups₁ : Matrix ν n₁ ℂ} {Ups₂ : Matrix ν n₂ ℂ}
    (hCv₁ : sys₁.Cv = 0) (hCv₂ : sys₂.Cv = 0)
    (hobs : Matrix.IsObservable S L) (hctrl : Matrix.IsControllable S Lstar)
    (hdisj₁ : Disjoint (matrixSpectrum S) sys₁.poleSet)
    (hdisj₂ : Disjoint (matrixSpectrum S) sys₂.poleSet)
    (hSylvR₁ : sys₁.IsRightSecondOrderSylvester S L Pi₁)
    (hSylvR₂ : sys₂.IsRightSecondOrderSylvester S L Pi₂)
    (hCasc₁ : IsCascadeSylvester sys₁ S Pi₁ PiZ₁)
    (hCasc₂ : IsCascadeSylvester sys₂ S Pi₂ PiZ₂)
    (hSylvL₁ : S ^ 2 * Ups₁ * sys₁.M + S * Ups₁ * sys₁.D + Ups₁ * sys₁.K = -(Lstar * sys₁.Cp))
    (hSylvL₂ : S ^ 2 * Ups₂ * sys₂.M + S * Ups₂ * sys₂.D + Ups₂ * sys₂.K = -(Lstar * sys₂.Cp))
    (hX_eq : (2 : ℂ) • (Ups₁ * sys₁.M * Pi₁ * S) + Ups₁ * sys₁.D * Pi₁ =
      (2 : ℂ) • (Ups₂ * sys₂.M * Pi₂ * S) + Ups₂ * sys₂.D * Pi₂) :
    (∀ s : ℂ, IsUnit (s • (1 : Matrix ν ν ℂ) - S) →
      let Rs := (s • (1 : Matrix ν ν ℂ) - S)⁻¹
      let D₁ := (S * Ups₁ * sys₁.M + Ups₁ * sys₁.D) * PiZ₁ + Ups₁ * sys₁.M * PiZ₁ * S
      let X₁ := (2 : ℂ) • (Ups₁ * sys₁.M * Pi₁ * S) + Ups₁ * sys₁.D * Pi₁
      Rs * D₁ + Rs * X₁ * Rs = D₁ * Rs - Rs * (Lstar * sys₁.Cp * PiZ₁) * Rs) ∧
    (-(sys₁.Cp * PiZ₁) = -(sys₂.Cp * PiZ₂)) ∧
    (∀ s ∈ matrixSpectrum S, ∀ k < S.charpoly.rootMultiplicity s,
      derivComplexMoment sys₁ k s = derivComplexMoment sys₂ k s) := by
  have hLap : ∀ s : ℂ, IsUnit (s • (1 : Matrix ν ν ℂ) - S) →
      let Rs := (s • (1 : Matrix ν ν ℂ) - S)⁻¹
      let D₁ := (S * Ups₁ * sys₁.M + Ups₁ * sys₁.D) * PiZ₁ + Ups₁ * sys₁.M * PiZ₁ * S
      let X₁ := (2 : ℂ) • (Ups₁ * sys₁.M * Pi₁ * S) + Ups₁ * sys₁.D * Pi₁
      Rs * D₁ + Rs * X₁ * Rs = D₁ * Rs - Rs * (Lstar * sys₁.Cp * PiZ₁) * Rs := by
    intro s hs Rs D₁ X₁
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hs
    have hcom := cascade_steadyState_sylvester hSylvL₁ hCasc₁
    change S * D₁ - D₁ * S + X₁ = -(Lstar * sys₁.Cp * PiZ₁) at hcom
    have hSD : (s • (1 : Matrix ν ν ℂ) - S) * D₁ - D₁ * (s • (1 : Matrix ν ν ℂ) - S) =
        -(S * D₁ - D₁ * S) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]; abel
    have hid : D₁ * (s • (1 : Matrix ν ν ℂ) - S) - (s • (1 : Matrix ν ν ℂ) - S) * D₁ + X₁ =
        -(Lstar * sys₁.Cp * PiZ₁) := by
      rw [← hcom]; rw [show D₁ * (s • (1 : Matrix ν ν ℂ) - S) - (s • (1 : Matrix ν ν ℂ) - S) * D₁ =
        -((s • (1 : Matrix ν ν ℂ) - S) * D₁ - D₁ * (s • (1 : Matrix ν ν ℂ) - S)) by abel, hSD,
        neg_neg]
    have hmul := congrArg (fun M ↦ Rs * M * Rs) hid
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul] at hmul
    rw [Matrix.mul_sub Rs (D₁ * (s • (1 : Matrix ν ν ℂ) - S)) _, Matrix.sub_mul] at hmul
    simp only [Matrix.mul_assoc] at hmul
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc Rs _ (D₁ * Rs),
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at hmul
    calc Rs * D₁ + Rs * X₁ * Rs
        = Rs * D₁ - D₁ * Rs + Rs * (X₁ * Rs) + D₁ * Rs := by
          simp only [Matrix.mul_assoc]; abel
      _ = -(Rs * (Lstar * (sys₁.Cp * (PiZ₁ * Rs)))) + D₁ * Rs := by rw [hmul]
      _ = D₁ * Rs - Rs * (Lstar * sys₁.Cp * PiZ₁) * Rs := by
          simp only [Matrix.mul_assoc]; abel
  let D₁ := (S * Ups₁ * sys₁.M + Ups₁ * sys₁.D) * PiZ₁ + Ups₁ * sys₁.M * PiZ₁ * S
  let D₂ := (S * Ups₂ * sys₂.M + Ups₂ * sys₂.D) * PiZ₂ + Ups₂ * sys₂.M * PiZ₂ * S
  let ΔD := D₁ - D₂
  let w : Matrix (Fin 1) ν ℂ := -(sys₁.Cp * PiZ₁) - -(sys₂.Cp * PiZ₂)
  have hcom1 := cascade_steadyState_sylvester hSylvL₁ hCasc₁
  have hcom2 := cascade_steadyState_sylvester hSylvL₂ hCasc₂
  dsimp only at hcom1 hcom2
  have hLw : Lstar * w = S * ΔD - ΔD * S := by
    have heq : Lstar * w = -(Lstar * sys₁.Cp * PiZ₁) - -(Lstar * sys₂.Cp * PiZ₂) := by
      simp only [w, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc]
    rw [heq, ← hcom1, ← hcom2, hX_eq]
    dsimp [ΔD, D₁, D₂]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hobsT : Matrix.IsObservable Sᵀ Lstarᵀ :=
    Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  have hw0 : (fun j : ν ↦ w 0 j) = 0 := by
    refine Matrix.isObservable_iff_forall_fin.mp hobsT (fun j ↦ w 0 j) fun k ↦ ?_
    ext r
    obtain rfl := Subsingleton.elim r 0
    have htr : (w * (S ^ (k : ℕ) * Lstar)) 0 0 = 0 := by
      have h1 : (w * (S ^ (k : ℕ) * Lstar)) 0 0 = (w * (S ^ (k : ℕ) * Lstar)).trace := by
        simp [Matrix.trace, Matrix.diag]
      have h2 : (w * (S ^ (k : ℕ) * Lstar)).trace = (S ^ (k : ℕ) * (Lstar * w)).trace := by
        rw [Matrix.trace_mul_comm w (S ^ (k : ℕ) * Lstar), Matrix.mul_assoc]
      have h3 : (S ^ (k : ℕ) * (Lstar * w)).trace = 0 := by
        rw [hLw, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc (S ^ (k : ℕ)) S ΔD,
          ← pow_succ, pow_succ', Matrix.mul_assoc S, ← Matrix.mul_assoc (S ^ (k : ℕ)) ΔD S,
          Matrix.trace_mul_comm (S ^ (k : ℕ) * ΔD) S, sub_self]
      exact h1.trans (h2.trans h3)
    have hent : ((Lstarᵀ * Sᵀ ^ (k : ℕ)) *ᵥ fun j ↦ w 0 j) 0 = (w * (S ^ (k : ℕ) * Lstar)) 0 0 := by
      rw [← Matrix.transpose_pow, ← Matrix.transpose_mul]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hent, htr, Pi.zero_apply]
  have hcp_eq : -(sys₁.Cp * PiZ₁) = -(sys₂.Cp * PiZ₂) := by
    refine sub_eq_zero.mp ?_
    ext r j
    obtain rfl := Subsingleton.elim r 0
    exact congrFun hw0 j
  exact ⟨hLap, hcp_eq,
    (derivComplexMomentsEqAtSpectrum_iff_cp_piZ_eq hCv₁ hCv₂ hobs hdisj₁ hdisj₂
      hSylvR₁ hSylvR₂ hCasc₁ hCasc₂).mpr hcp_eq⟩

private lemma isObservable_jordan2 :
    Matrix.IsObservable (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) (Matrix.of ![![(1 : ℂ), 0]]) := by
  rw [Matrix.isObservable_iff_pbh]
  intro lam v hv heig hLv
  have hL0 := congrFun hLv 0
  have he0 := congrFun heig 0; have he1 := congrFun heig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val',
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue] at hL0 he0 he1
  have hv0 : v 0 = 0 := by linear_combination hL0
  rw [hv0, mul_zero] at he0 he1
  have hv1 : v 1 = 0 := by linear_combination he0
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

private lemma not_isControllable_jordan2_top :
    ¬ Matrix.IsControllable (Matrix.of ![![(0 : ℂ), 1], ![0, 0]])
      (Matrix.of ![![(1 : ℂ)], ![0]]) := by
  intro hctrl
  have hobs := Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  have hpbh := Matrix.isObservable_iff_pbh.mp hobs 0 ![0, 1] (by
    intro h; have h1 := congrFun h 1; simp at h1) (by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]) (by
    ext r; fin_cases r; simp [Matrix.mulVec, dotProduct])
  exact hpbh

/-- **Counterexample for Section IV-B Theorem 5 (`main_V05arXiv_ExtendedVersion.tex:1028–1033`,
Appendix H)**:
two asymptotically stable `Fin 1` systems sharing `S = [[0, 1], [0, 0]]`, `L = [1, 0]`,
`Lstar = Lᴴ = [1, 0]ᵀ` (`(S, L)` observable, `(S, Lstar)` **not** controllable), identical
forcing `X = 2 * Ups * M * Pi * S + Ups * D * Pi = [[-2, 2], [0, 0]]`, and identical
Laplace steady-state expression `(s • 1 - S)⁻¹ * X * (s • 1 - S)⁻¹` for all
`s ∉ σ(S)`, yet unequal `-(Cp * PiZ)` and unequal second derivative `W''(0)`
(`derivComplexMoment sysA 1 0 = -6 ≠ -10 = derivComplexMoment sysB 1 0`). -/
theorem erratum_thm4_jordan_counterexample :
    ∃ (sysA sysB : SecondOrderSystem (Fin 1) (Fin 1) (Fin 1) ℂ)
      (S : Matrix (Fin 2) (Fin 2) ℂ) (L : Matrix (Fin 1) (Fin 2) ℂ)
      (Lstar : Matrix (Fin 2) (Fin 1) ℂ)
      (PiA PiB PiZA PiZB : Matrix (Fin 1) (Fin 2) ℂ)
      (UpsA UpsB : Matrix (Fin 2) (Fin 1) ℂ),
      IsUnit sysA.M ∧ IsUnit sysB.M ∧
      sysA.Cv = 0 ∧ sysB.Cv = 0 ∧
      sysA.IsAsymptoticallyStable ∧ sysB.IsAsymptoticallyStable ∧
      Lstar = Lᴴ ∧ Matrix.IsObservable S L ∧ ¬ Matrix.IsControllable S Lstar ∧
      (∀ s ∈ matrixSpectrum S, s.re = 0) ∧
      Disjoint (matrixSpectrum S) sysA.poleSet ∧ Disjoint (matrixSpectrum S) sysB.poleSet ∧
      sysA.IsRightSecondOrderSylvester S L PiA ∧ sysB.IsRightSecondOrderSylvester S L PiB ∧
      IsCascadeSylvester sysA S PiA PiZA ∧ IsCascadeSylvester sysB S PiB PiZB ∧
      (S ^ 2 * UpsA * sysA.M + S * UpsA * sysA.D + UpsA * sysA.K = -(Lstar * sysA.Cp)) ∧
      (S ^ 2 * UpsB * sysB.M + S * UpsB * sysB.D + UpsB * sysB.K = -(Lstar * sysB.Cp)) ∧
      ((2 : ℂ) • (UpsA * sysA.M * PiA * S) + UpsA * sysA.D * PiA =
        (2 : ℂ) • (UpsB * sysB.M * PiB * S) + UpsB * sysB.D * PiB) ∧
      (∀ s ∉ matrixSpectrum S,
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S)⁻¹ *
          ((2 : ℂ) • (UpsA * sysA.M * PiA * S) + UpsA * sysA.D * PiA) *
          (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S)⁻¹ =
        (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S)⁻¹ *
          ((2 : ℂ) • (UpsB * sysB.M * PiB * S) + UpsB * sysB.D * PiB) *
          (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S)⁻¹) ∧
      -(sysA.Cp * PiZA) ≠ -(sysB.Cp * PiZB) ∧
      derivComplexMoment sysA 1 0 ≠ derivComplexMoment sysB 1 0 := by
  let sysA : SecondOrderSystem (Fin 1) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := (2 : ℂ) • 1, K := 1, B := 1, Cp := 1, Cv := 0 }
  let sysB : SecondOrderSystem (Fin 1) (Fin 1) (Fin 1) ℂ :=
    { M := (12 : ℂ) • 1, D := (8 : ℂ) • 1, K := (2 : ℂ) • 1, B := 1, Cp := 1, Cv := 0 }
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  let L : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
  let Lstar : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let PiA : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, -2]]
  let PiB : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1 / 2, -2]]
  let PiZA : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![2, -6]]
  let PiZB : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![2, -10]]
  let UpsA : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![-1], ![0]]
  let UpsB : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![-1 / 2], ![0]]
  have hMA : IsUnit sysA.M := isUnit_one
  have hMB : IsUnit sysB.M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]; simp [sysB]
  have hLstar : Lstar = Lᴴ := by ext i j; fin_cases i <;> fin_cases j <;> simp [L, Lstar]
  refine ⟨sysA, sysB, S, L, Lstar, PiA, PiB, PiZA, PiZB, UpsA, UpsB,
    hMA, hMB, rfl, rfl, ?_⟩
  have hspecS : matrixSpectrum S = {0} := by
    ext z; rw [mem_matrixSpectrum_iff, Matrix.det_fin_two]
    simp [S, Set.mem_singleton_iff]
  have hstabA : sysA.IsAsymptoticallyStable := by
    rw [SecondOrderSystem.isAsymptoticallyStable_iff]
    intro s hs
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_one, Matrix.quadPencilEval_apply] at hs
    simp only [sysA, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hs
    have hsq : (s + 1) ^ 2 = 0 := by linear_combination hs
    have hs1 : s = -1 := by linear_combination sq_eq_zero_iff.mp hsq
    rw [hs1]; norm_num
  have hstabB : sysB.IsAsymptoticallyStable := by
    rw [SecondOrderSystem.isAsymptoticallyStable_iff]
    intro s hs
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_one, Matrix.quadPencilEval_apply] at hs
    simp only [sysB, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hs
    have hsB : 12 * s ^ 2 + 8 * s + 2 = 0 := by linear_combination hs
    have hre := congrArg Complex.re hsB; have him := congrArg Complex.im hsB
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im, sq, add_zero] at hre him
    by_cases him0 : s.im = 0
    · rw [him0] at hre; nlinarith [sq_nonneg (s.re + 1 / 3)]
    · have hlin : 24 * s.re + 8 = 0 :=
        (mul_eq_zero.mp (by linear_combination him : s.im * (24 * s.re + 8) = 0)).resolve_left him0
      linarith
  have hdisjA : Disjoint (matrixSpectrum S) sysA.poleSet := by
    rw [hspecS, Set.disjoint_singleton_left, SecondOrderSystem.mem_poleSet_iff,
      Matrix.det_fin_one, Matrix.quadPencilEval_apply]; simp [sysA]
  have hdisjB : Disjoint (matrixSpectrum S) sysB.poleSet := by
    rw [hspecS, Set.disjoint_singleton_left, SecondOrderSystem.mem_poleSet_iff,
      Matrix.det_fin_one, Matrix.quadPencilEval_apply]; simp [sysB]
  have hSylvRA : sysA.IsRightSecondOrderSylvester S L PiA := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      simp [sysA, S, L, PiA, sq, Matrix.mul_apply]
  have hSylvRB : sysB.IsRightSecondOrderSylvester S L PiB := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      simp [sysB, S, L, PiB, sq, Matrix.mul_apply]; norm_num
  have hCascA : IsCascadeSylvester sysA S PiA PiZA := by
    rw [isCascadeSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      simp [sysA, S, PiA, PiZA, sq]; norm_num
  have hCascB : IsCascadeSylvester sysB S PiB PiZB := by
    rw [isCascadeSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      simp [sysB, S, PiB, PiZB, sq] <;> norm_num
  have hSylvLA :
      S ^ 2 * UpsA * sysA.M + S * UpsA * sysA.D + UpsA * sysA.K = -(Lstar * sysA.Cp) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sysA, S, Lstar, UpsA, sq]
  have hSylvLB :
      S ^ 2 * UpsB * sysB.M + S * UpsB * sysB.D + UpsB * sysB.K = -(Lstar * sysB.Cp) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sysB, S, Lstar, UpsB, sq]; norm_num
  have hXeq : (2 : ℂ) • (UpsA * sysA.M * PiA * S) + UpsA * sysA.D * PiA =
      (2 : ℂ) • (UpsB * sysB.M * PiB * S) + UpsB * sysB.D * PiB := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sysA, sysB, S, PiA, PiB, UpsA, UpsB] <;> norm_num
  have hCpNe : -(sysA.Cp * PiZA) ≠ -(sysB.Cp * PiZB) := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [sysA, sysB, PiZA, PiZB] at h01
  have hMomNe : derivComplexMoment sysA 1 0 ≠ derivComplexMoment sysB 1 0 := by
    have hsA0 : (0 : ℂ) ∉ sysA.poleSet := Set.disjoint_left.mp hdisjA (by simp [hspecS])
    have hsB0 : (0 : ℂ) ∉ sysB.poleSet := Set.disjoint_left.mp hdisjB (by simp [hspecS])
    have h0S : ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, sq, Matrix.mul_apply]
    let e₁ : Fin 2 → ℂ := ![0, 1]
    have he₁_pow : (((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) ^ 2) *ᵥ e₁ = 0 := by
      rw [h0S, Matrix.zero_mulVec]
    have hA := mulVec_neg_cp_piZ_siso_of_pow_eq_zero rfl hSylvRA hCascA hsA0 he₁_pow
    have hB := mulVec_neg_cp_piZ_siso_of_pow_eq_zero rfl hSylvRB hCascB hsB0 he₁_pow
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hA hB
    have hL0e : ((L * ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) ^ 0) *ᵥ e₁) 0 = 0 := by
      simp [L, e₁, Matrix.mulVec, dotProduct]
    have hL1e : ((L * ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) ^ 1) *ᵥ e₁) 0 = -1 := by
      simp [L, S, e₁, Matrix.mulVec, dotProduct]
    rw [hL0e, hL1e, mul_zero, zero_add] at hA hB
    have hLHS_A : ((-(sysA.Cp * PiZA)) *ᵥ e₁) 0 = 6 := by
      simp [sysA, PiZA, e₁, Matrix.mulVec, dotProduct]
    have hLHS_B : ((-(sysB.Cp * PiZB)) *ᵥ e₁) 0 = 10 := by
      simp [sysB, PiZB, e₁, Matrix.mulVec, dotProduct]
    rw [hLHS_A] at hA; rw [hLHS_B] at hB
    intro heq
    have hdA : derivComplexMoment sysA 1 0 = -6 := by linear_combination hA
    have hdB : derivComplexMoment sysB 1 0 = -10 := by linear_combination hB
    rw [hdA, hdB] at heq; norm_num at heq
  refine ⟨hstabA, hstabB, hLstar, isObservable_jordan2, not_isControllable_jordan2_top,
    fun s hs ↦ by simp only [hspecS, Set.mem_singleton_iff] at hs; rw [hs]; simp,
    hdisjA, hdisjB, hSylvRA, hSylvRB, hCascA, hCascB, hSylvLA, hSylvLB, hXeq,
    fun s hs ↦ by rw [hXeq], hCpNe, hMomNe⟩

end Theorem4CascadeRecovery

end Papers.arxiv_2305_01254
