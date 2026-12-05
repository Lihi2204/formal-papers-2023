/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.ScaledPencilDeriv

import PaperLib.Analysis.Spectral.RiccatiDecoupling.PolynomialPencil
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Eigenvalue Perturbation (Theorem 1(a)) and Zero-Root Puiseux Counterexample

Formalizes the Lidskii--Moro--Burke--Overton eigenvalue perturbation asymptotics and simple-root
Puiseux series (`Theorem 1(a)`) together with the simple zero-eigenvalue counterexample
(`\gamma_i^{(\rho)} = 0`, `\rho \ge 2`) under standard Lean axioms for Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2311_12219.analyticAt_pencilCharPoly_coeff`,
  `Papers.arxiv_2311_12219.charpoly_eq_mul_of_bijective`,
  `Papers.arxiv_2311_12219.pencilCharPoly_hatPencil_eq_C_mul_comp`,
  `Papers.arxiv_2311_12219.roots_pencilCharPoly_hatPencil_map`,
  `Papers.arxiv_2311_12219.pencilCharPoly_hatPencil_zero_ne_zero`,
  `Papers.arxiv_2311_12219.jordanTheta_rootMultiplicity_eq_one`,
  `Papers.arxiv_2311_12219.rootMultiplicity_hatPencil_zero_eq_one`,
  `Papers.arxiv_2311_12219.exists_riccati_hatPencil_data`: characteristic polynomial and
  Riccati-decoupled pencil bridges.
* `Papers.arxiv_2311_12219.exists_pencilEigenvalues_and_roots`,
  `Papers.arxiv_2311_12219.theorem_1a_eigenvalues`,
  `Papers.arxiv_2311_12219.theorem_1a_simple_puiseux`: first-order eigenvalue asymptotics and
  convergent `t^{1/\rho}`-Puiseux expansions for simple nonzero (or `\rho = 1`) eigenvalues.
* `Papers.arxiv_2311_12219.erratum_1_simple_zero_puiseux_counterexample`: genuine-matrix
  counterexample for `\rho = 3`, `\gamma_1^{(3)} = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* `(\ref{thm1})(a)` (`lines 438-460`): `exists_pencilEigenvalues_and_roots`,
  `theorem_1a_eigenvalues`, `theorem_1a_simple_puiseux`.
* `lines 805-845`: `pencilCharPoly_hatPencil_eq_C_mul_comp`,
  `roots_pencilCharPoly_hatPencil_map`, `rootMultiplicity_hatPencil_zero_eq_one`.

## Formalization Notes

In `Theorem 1(a)` (`lines 455-460` of `arXiv:2311.12219`), the second sentence states a
convergent `t^{1/\rho}`-Puiseux series for any simple eigenvalue `\gamma_i^{(\rho)}` of the
projected pencil `(\ref{pen})`. When `\rho \ge 2` and `\gamma_i^{(\rho)} = 0`, the root
`\mu_{ij}^{(\rho)} = 0` has multiplicity `\rho \ge 2` in `\mu \wh U(0) - \wh V(0)` and the
perturbed eigenvalues need not admit `t^{1/\rho}`-Puiseux expansions on `(0, r)`, as shown by
`erratum_1_simple_zero_puiseux_counterexample` (`k = 3`, `s = (0, 0, 1)`, `A = J_3(0)`,
`D = e_{2,1}`, where `(A + t D)` has eigenvalues `0, \pm t^{1/2}`). Adding the hypothesis
`\rho = 1 \lor \gamma_i^{(\rho)} \ne 0` (`ρ.1 = 0 ∨ γ ≠ 0` in 0-based `Fin k`) yields the sharp
statement proved in `theorem_1a_simple_puiseux`.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial Filter Metric Set Topology
open scoped Matrix Matrix.Norms.Elementwise Topology NNReal ENNReal

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-! ### 1. Characteristic polynomial bridge and `hatPencil` properties -/

/-- Every coefficient of `pencilCharPoly (U z) (V z)` is analytic at `z₀` whenever `U` and `V`
are analytic at `z₀`. -/
theorem analyticAt_pencilCharPoly_coeff {m : Type*} [Fintype m] [DecidableEq m]
    {U V : ℂ → Matrix m m ℂ} {z₀ : ℂ} (hU : AnalyticAt ℂ U z₀) (hV : AnalyticAt ℂ V z₀) (d : ℕ) :
    AnalyticAt ℂ (fun z ↦ (pencilCharPoly (U z) (V z)).coeff d) z₀ := by
  classical
  have hprod : ∀ (p : m → ℂ → ℂ[X]), (∀ i r, AnalyticAt ℂ (fun z ↦ (p i z).coeff r) z₀) →
      ∀ (t : Finset m) r, AnalyticAt ℂ (fun z ↦ (∏ i ∈ t, p i z).coeff r) z₀ := fun p hp t ↦ by
    induction t using Finset.induction_on with
    | empty => exact fun _ ↦ by simpa using analyticAt_const
    | insert a t hat ih =>
      intro r; simp_rw [Finset.prod_insert hat, coeff_mul]
      exact Finset.analyticAt_fun_sum _ fun ij _ ↦ (hp a ij.1).mul (ih ij.2)
  simp only [pencilCharPoly_def, det_apply, Units.smul_def, zsmul_eq_mul]
  rw [show (fun z ↦ (∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) *
        ∏ i : m, ((X : ℂ[X]) • (U z).map C - (V z).map C) (σ i) i).coeff d) =
      fun z ↦ ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ i : m, ((X : ℂ[X]) • (U z).map C - (V z).map C) (σ i) i).coeff d from by
    ext z; rw [← lcoeff_apply, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp,
      lcoeff_apply, coeff_C_mul]]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul (hprod _ (fun i r ↦ ?_) _ d)
  have hu := analyticAt_iff.mp hU (σ i) i; have hv := analyticAt_iff.mp hV (σ i) i
  rcases r with _ | _ | r <;> simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, coeff_sub, coeff_X_mul_zero, coeff_C_zero, zero_sub, coeff_X_mul, coeff_C_succ,
    sub_zero]
  exacts [hv.neg, by simpa using hu, analyticAt_const]

/-- Block upper-triangular similarity via a bijective column basis `S` factors `M.charpoly` as
`B₁₁.charpoly * B₂₂.charpoly`. -/
theorem charpoly_eq_mul_of_bijective {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {M : Matrix n n ℂ} {S : Matrix n (m₁ ⊕ m₂) ℂ}
    {B₁₁ : Matrix m₁ m₁ ℂ} {B₁₂ : Matrix m₁ m₂ ℂ} {B₂₂ : Matrix m₂ m₂ ℂ}
    (hBij : Function.Bijective S.toLin') (hSim : M * S = S * fromBlocks B₁₁ B₁₂ 0 B₂₂) :
    M.charpoly = B₁₁.charpoly * B₂₂.charpoly := by
  let e : (m₁ ⊕ m₂ → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.ofBijective S.toLin' hBij
  have hconj : e.symm.conj M.toLin' = (fromBlocks B₁₁ B₁₂ 0 B₂₂).toLin' :=
    LinearMap.ext fun v ↦ e.injective <| by
      change e (e.symm (M.toLin' (e v))) = _; rw [e.apply_symm_apply]
      simpa [e, ← toLin'_mul] using congrArg (·.toLin' v) hSim
  rw [← charpoly_toLin', ← e.symm.charpoly_conj M.toLin', hconj, charpoly_toLin',
    charpoly_fromBlocks_zero₂₁]

/-- Characteristic-polynomial identity for `z ≠ 0` relating the deflated pencil `(hatPencilU,
hatPencilV)` to the shifted characteristic polynomial of
`lam₀ • 1 + jordanNilp s + z ^ (ρ.1 + 1) • M (z ^ (ρ.1 + 1))`. -/
theorem pencilCharPoly_hatPencil_eq_C_mul_comp (Ξ : Matrix n (JordanIdx s) ℂ)
    (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (lam₀ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      pencilCharPoly (hatPencilU Ξ Ξc D ρ z)
        (hatPencilV Ξ Ξc D ρ (fun w ↦ M (w ^ (ρ.1 + 1))) z) =
      C c * (lam₀ • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) + jordanNilp s +
        z ^ (ρ.1 + 1) • M (z ^ (ρ.1 + 1))).charpoly.comp (C lam₀ + C z * X) := by
  obtain ⟨sd, hsd, hhat⟩ := pencilCharPoly_hatPencil_eq Ξ Ξc D ρ (fun w ↦ M (w ^ (ρ.1 + 1))) z
  have hL := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (isUnit_jordanScaleL s ρ hz))
  have hR := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (isUnit_jordanScaleR s ρ hz))
  refine ⟨sd * (jordanScaleL s ρ z).det * (jordanScaleR s ρ z).det,
    mul_ne_zero (mul_ne_zero hsd hL) hR, Polynomial.funext fun μ ↦ ?_⟩
  simp only [hhat, eval_mul, eval_C, eval_pencilCharPoly, eval_comp, eval_add, eval_X,
    eval_charpoly]
  have hmat : scalar (JordanIdx s) (lam₀ + z * μ) -
      (lam₀ • 1 + jordanNilp s + z ^ (ρ.1 + 1) • M (z ^ (ρ.1 + 1))) =
      z • μ • 1 - (jordanNilp s + z ^ (ρ.1 + 1) • M (z ^ (ρ.1 + 1))) := by
    ext p q; by_cases hpq : p = q <;> simp [hpq, scalar_apply]
  have hsc := congrArg det
    (jordanScaleL_mul_pencil_mul_jordanScaleR s ρ (fun w ↦ M (w ^ (ρ.1 + 1))) hz μ)
  rw [det_mul, det_mul, ← hmat] at hsc; rw [← hsc]; ring

/-- For `z ≠ 0`, mapping the root multiset of `(hatPencilU, hatPencilV)` by `μ ↦ lam₀ + z * μ`
yields the root multiset of `(lam₀ • 1 + jordanNilp s + z^(ρ+1) • M (z^(ρ+1))).charpoly`. -/
theorem roots_pencilCharPoly_hatPencil_map (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ)
    (lam₀ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (pencilCharPoly (hatPencilU Ξ Ξc D ρ z)
      (hatPencilV Ξ Ξc D ρ (fun w ↦ M (w ^ (ρ.1 + 1))) z)).roots.map (fun μ ↦ lam₀ + z * μ) =
      (lam₀ • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) + jordanNilp s +
        z ^ (ρ.1 + 1) • M (z ^ (ρ.1 + 1))).charpoly.roots := by
  obtain ⟨c, hc, hpoly⟩ := pencilCharPoly_hatPencil_eq_C_mul_comp Ξ Ξc D ρ M lam₀ hz
  have haff : ∀ m : Multiset ℂ, (m.map fun r ↦ X - C r).prod.comp (C lam₀ + C z * X) =
      C (z ^ m.card) * ((m.map fun r ↦ (r - lam₀) / z).map fun a ↦ X - C a).prod := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      have hl : (X - C r).comp (C lam₀ + C z * X) = C z * (X - C ((r - lam₀) / z)) := by
        simp only [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hz, C_sub]; ring
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comp, ih, hl,
        pow_succ', C_mul]; ring
  let A₁ := lam₀ • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) + jordanNilp s +
    z ^ (ρ.1 + 1) • M (z ^ (ρ.1 + 1))
  have hsplit : A₁.charpoly = (A₁.charpoly.roots.map fun r ↦ X - C r).prod := by
    simpa [A₁.charpoly_monic.leadingCoeff] using (C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits A₁.charpoly).natDegree_eq_card_roots.symm).symm
  rw [hpoly, roots_C_mul _ hc]
  conv_lhs => rw [hsplit, haff, roots_C_mul _ (pow_ne_zero _ hz),
    roots_multiset_prod_X_sub_C, Multiset.map_map]
  have hid : (fun r : ℂ ↦ lam₀ + z * ((r - lam₀) / z)) = id := by ext r; dsimp; field_simp; ring
  simp [hid]; rfl

/-- Under `M 0 = jordanD11 Ξ Ξc D` and `IsUnit (jordanWSucc Ξ Ξc D ρ)`, the deflated pencil
characteristic polynomial at `z = 0` is nonzero. -/
theorem pencilCharPoly_hatPencil_zero_ne_zero {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ} (hM0 : M 0 = jordanD11 Ξ Ξc D)
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    pencilCharPoly (hatPencilU Ξ Ξc D ρ 0) (hatPencilV Ξ Ξc D ρ M 0) ≠ 0 := by
  rw [pencilCharPoly_hatPencil_zero hM0 hWSucc]
  have hdet := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (isUnit_hatV33 hWSucc).neg)
  have hcomp := (jordanS Ξ Ξc D ρ ρ).charpoly_monic.comp (monic_X_pow (ρ.1 + 1))
    (by rw [natDegree_X_pow]; exact Nat.succ_ne_zero ρ.1)
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hdet) (pow_ne_zero _ X_ne_zero)) hcomp.ne_zero

/-- If `γ` is a simple root of `pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)`,
`μ ^ (ρ.1 + 1) = γ`, and `ρ.1 = 0 ∨ γ ≠ 0`, then `μ` is a simple root of
`(jordanTheta Ξ Ξc D ρ).charpoly`. -/
theorem jordanTheta_rootMultiplicity_eq_one {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k} {γ μ : ℂ}
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hsimple : (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).rootMultiplicity γ = 1)
    (hμ : μ ^ (ρ.1 + 1) = γ) (hnd : ρ.1 = 0 ∨ γ ≠ 0) :
    (jordanTheta Ξ Ξc D ρ).charpoly.rootMultiplicity μ = 1 := by
  have hdetW := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hWSucc.neg)
  obtain ⟨hS_r, hS_d⟩ := rootMultiplicity_eq_one_iff.mp
    (by rwa [pencilCharPoly_jordanPenU_jordanW hWSucc, rootMultiplicity_C_mul hdetW] at hsimple)
  have hμ_ne : ((ρ.1 + 1 : ℕ) : ℂ) * μ ^ ρ.1 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ρ.1)) <| by
      rcases hnd with h0 | hγ
      · simp [h0]
      · exact pow_ne_zero _ fun h ↦ hγ (by simpa [h] using hμ.symm)
  rw [charpoly_jordanTheta, rootMultiplicity_eq_one_iff]
  refine ⟨by simpa [IsRoot, hμ] using hS_r, ?_⟩
  simp only [derivative_comp, derivative_X_pow, eval_mul, eval_comp, eval_pow, eval_X, eval_C,
    Nat.add_sub_cancel, hμ]; exact mul_ne_zero hμ_ne hS_d

/-- Simple-root transfer to `(hatPencilU, hatPencilV)` at `z = 0` under `ρ.1 = 0 ∨ γ ≠ 0`. -/
theorem rootMultiplicity_hatPencil_zero_eq_one {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ} {γ μ : ℂ} (hM0 : M 0 = jordanD11 Ξ Ξc D)
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hsimple : (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).rootMultiplicity γ = 1)
    (hμ : μ ^ (ρ.1 + 1) = γ) (hnd : ρ.1 = 0 ∨ γ ≠ 0) :
    (pencilCharPoly (hatPencilU Ξ Ξc D ρ 0)
      (hatPencilV Ξ Ξc D ρ M 0)).rootMultiplicity μ = 1 := by
  obtain ⟨hQ_r, hQ_d⟩ := rootMultiplicity_eq_one_iff.mp (by
    simpa [charpoly_jordanTheta] using jordanTheta_rootMultiplicity_eq_one hWSucc hsimple hμ hnd)
  have hdetV := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (isUnit_hatV33 hWSucc).neg)
  let R₀ : ℂ[X] := C (-hatV33 Ξ Ξc D ρ).det * X ^ Fintype.card (HatIdx1 s ρ)
  have hR₀ : R₀.eval μ ≠ 0 := by
    simp only [R₀, eval_mul, eval_C, eval_pow, eval_X]; refine mul_ne_zero hdetV ?_
    rcases hnd with h0 | hγ
    · have : IsEmpty (HatIdx1 s ρ) := ⟨fun p ↦ by have : p.blk.1.1 < ρ.1 := p.blk.2; omega⟩
      simp [Fintype.card_eq_zero]
    · exact pow_ne_zero _ fun h ↦ hγ (by simpa [h] using hμ.symm)
  rw [pencilCharPoly_hatPencil_zero hM0 hWSucc, rootMultiplicity_eq_one_iff]
  change (R₀ * _).IsRoot μ ∧ (R₀ * _).derivative.eval μ ≠ 0
  refine ⟨by simp [IsRoot, hQ_r.eq_zero], ?_⟩
  rw [derivative_mul, eval_add, eval_mul, eval_mul, hQ_r.eq_zero, mul_zero, zero_add]
  exact mul_ne_zero hR₀ hQ_d

/-! ### 2. First-order eigenvalue asymptotics and simple-eigenvalue Puiseux series -/

/-- Analytic Riccati decoupling of the `lam₀`-isotypic Jordan block paired with coefficient
analyticity and degree bounds for the `z ^ (ρ.1 + 1)`-rescaled deflated pencil. -/
theorem exists_riccati_hatPencil_data {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} (ρ : Fin k)
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂) :
    ∃ P : ℂ → Matrix mc (JordanIdx s) ℂ,
      let M := fun t ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t
      let Mz := fun w ↦ M (w ^ (ρ.1 + 1))
      AnalyticAt ℂ P 0 ∧ P 0 = 0 ∧ AnalyticAt ℂ Mz 0 ∧ Mz 0 = jordanD11 Ξ Ξc D ∧
        (∀ᶠ t : ℂ in 𝓝 0,
          (A + t • D) * fromCols (Ξ + Ξc * P t) Ξc = fromCols (Ξ + Ξc * P t) Ξc *
            fromBlocks (lam₀ • 1 + jordanNilp s + t • M t) (t • jordanD12 Ξ Ξc D) 0
              (A₂₂ + t • (jordanD22 Ξ Ξc D - P t * jordanD12 Ξ Ξc D)) ∧
          (A + t • D) * (Ξ + Ξc * P t) = (Ξ + Ξc * P t) * (lam₀ • 1 + jordanNilp s + t • M t) ∧
          Function.Bijective (fromCols (Ξ + Ξc * P t) Ξc).toLin') ∧
        (∀ d ≤ Fintype.card (HatIdx s ρ), AnalyticAt ℂ (fun z ↦
          (pencilCharPoly (hatPencilU Ξ Ξc D ρ z) (hatPencilV Ξ Ξc D ρ Mz z)).coeff d) 0) ∧
        (∀ᶠ z in 𝓝 (0 : ℂ), (pencilCharPoly (hatPencilU Ξ Ξc D ρ z)
          (hatPencilV Ξ Ξc D ρ Mz z)).natDegree ≤ Fintype.card (HatIdx s ρ)) := by
  obtain ⟨P, hP_an, hP0, hP_ev, _⟩ :=
    exists_analyticAt_jordan_riccati_decoupling (D := D) hBij hA hSpec
  have hMz_an : AnalyticAt ℂ
      (fun w ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P (w ^ (ρ.1 + 1))) 0 :=
    (analyticAt_const.add (analyticAt_fun_mul analyticAt_const hP_an)).comp_of_eq
      (analyticAt_id.pow _) (by simp)
  exact ⟨P, hP_an, hP0, hMz_an, by simp [hP0],
    hP_ev.mono fun _ h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun d _ ↦ analyticAt_pencilCharPoly_coeff (analyticAt_hatPencilU Ξ Ξc D ρ 0)
      (analyticAt_hatPencilV Ξ Ξc D ρ hMz_an) d,
    .of_forall fun _ ↦ natDegree_pencilCharPoly_le _ _⟩

private lemma rpow_inv_pow_succ {t : ℝ} (ht : 0 ≤ t) (d : ℕ) [NeZero d] :
    ((t ^ ((d : ℝ)⁻¹) : ℝ) : ℂ) ^ d = (t : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), Real.rpow_one]

/-- Existence of finite eigenvalue indexing `γ` of `(jordanPenU s ρ, jordanW Ξ Ξc D ρ)` and
`(ρ.1 + 1)`-th root indexing `μ` when `jordanWSucc Ξ Ξc D ρ` is invertible. -/
theorem exists_pencilEigenvalues_and_roots (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    ∃ (γ : Fin (s ρ) → ℂ) (μ : Fin (s ρ) → Fin (ρ.1 + 1) → ℂ),
      (Finset.univ : Finset (Fin (s ρ))).val.map γ =
        (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).roots ∧
      ∀ i, (Finset.univ : Finset (Fin (ρ.1 + 1))).val.map (μ i) =
        (X ^ (ρ.1 + 1) - C (γ i)).roots := by
  have hmk : ∀ (d : ℕ) (m : Multiset ℂ), m.card = d →
      ∃ f : Fin d → ℂ, (Finset.univ : Finset (Fin d)).val.map f = m := fun d m hc ↦ by
    let L := m.toList; have hl : L.length = d := by simpa [L] using hc
    let f : Fin d → ℂ := fun i ↦ L.get (i.cast hl.symm)
    have hf : List.ofFn f = L := List.ext_get (by simp [hl]) fun _ _ _ ↦ by simp [f]
    exact ⟨f, by rw [Fin.univ_def, Multiset.map_coe, ← List.ofFn_eq_map, hf]; exact m.coe_toList⟩
  obtain ⟨γ, hγ⟩ := hmk (s ρ) (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).roots <| by
    rw [pencilCharPoly_jordanPenU_jordanW_roots hWSucc,
      (IsAlgClosed.splits _).natDegree_eq_card_roots.symm, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  choose μ hμ using fun i ↦ hmk (ρ.1 + 1) (X ^ (ρ.1 + 1) - C (γ i)).roots (by
    rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm, natDegree_X_pow_sub_C])
  exact ⟨γ, μ, hγ, hμ⟩

/-- Under invertibility of `jordanWSucc Ξ Ξc D ρ`, `A + t • D` admits `(ρ.1 + 1) * s ρ`
eigenvalues counted with multiplicity satisfying
`lam i j t = lam₀ + t ^ (1 / (ρ.1 + 1)) * μ i j + o(t ^ (1 / (ρ.1 + 1)))` as `t → 0⁺`. -/
theorem theorem_1a_eigenvalues {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} {ρ : Fin k}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (γ : Fin (s ρ) → ℂ) (μ : Fin (s ρ) → Fin (ρ.1 + 1) → ℂ)
    (hγ : (Finset.univ : Finset (Fin (s ρ))).val.map γ =
      (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).roots)
    (hμ : ∀ i, (Finset.univ : Finset (Fin (ρ.1 + 1))).val.map (μ i) =
      (X ^ (ρ.1 + 1) - C (γ i)).roots) :
    ∃ lam : Fin (s ρ) → Fin (ρ.1 + 1) → ℝ → ℂ,
      (∀ᶠ t : ℝ in 𝓝[>] 0,
        (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).val.map (fun p ↦ lam p.1 p.2 t) ≤
          (A + t • D).charpoly.roots) ∧
      ∀ i j, (fun t : ℝ ↦ lam i j t - (lam₀ + ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ) * μ i j))
        =o[𝓝[>] 0] fun t : ℝ ↦ t ^ ((ρ.1 + 1 : ℝ)⁻¹) := by
  classical
  obtain ⟨P, -, -, -, hMz0, hP_ev, hF_an, hF_deg⟩ :=
    exists_riccati_hatPencil_data (D := D) ρ hBij hA hSpec
  let M := fun t ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t
  let Mz := fun w ↦ M (w ^ (ρ.1 + 1))
  let F : ℂ → ℂ[X] := fun z ↦ pencilCharPoly (hatPencilU Ξ Ξc D ρ z) (hatPencilV Ξ Ξc D ρ Mz z)
  have hF0_ne : F 0 ≠ 0 := pencilCharPoly_hatPencil_zero_ne_zero hMz0 hWSucc
  have hμ_le : (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).val.map (fun p ↦ μ p.1 p.2) ≤
      (F 0).roots := by
    have hS_eq : (jordanS Ξ Ξc D ρ ρ).charpoly = ∏ i : Fin (s ρ), (X - C (γ i)) := by
      have hsp := C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits (jordanS Ξ Ξc D ρ ρ).charpoly).natDegree_eq_card_roots.symm
      rw [(jordanS Ξ Ξc D ρ ρ).charpoly_monic.leadingCoeff, C_1, one_mul,
        ← pencilCharPoly_jordanPenU_jordanW_roots hWSucc, ← hγ, Multiset.map_map,
        ← Finset.prod_eq_multiset_prod] at hsp; exact hsp.symm
    have hdetV := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (isUnit_hatV33 hWSucc).neg)
    have hcomp_ne := ((jordanS Ξ Ξc D ρ ρ).charpoly_monic.comp (monic_X_pow (ρ.1 + 1))
      (by rw [natDegree_X_pow]; exact Nat.succ_ne_zero ρ.1)).ne_zero
    rw [show F 0 = C (-hatV33 Ξ Ξc D ρ).det * X ^ Fintype.card (HatIdx1 s ρ) *
        (jordanS Ξ Ξc D ρ ρ).charpoly.comp (X ^ (ρ.1 + 1)) from
        pencilCharPoly_hatPencil_zero hMz0 hWSucc,
      roots_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hdetV) (pow_ne_zero _ X_ne_zero))
        hcomp_ne), hS_eq, prod_comp,
      Finset.prod_congr rfl (fun i _ ↦ by simp : ∀ i ∈ Finset.univ, _ = X ^ (ρ.1 + 1) - C (γ i)),
      roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        (monic_X_pow_sub_C _ (Nat.succ_ne_zero _)).ne_zero)]
    refine le_add_of_nonneg_of_le (Multiset.zero_le _) ?_
    rw [← Finset.univ_product_univ, Finset.product_val]
    have hprod : ∀ (a : Multiset (Fin (s ρ))) (b : Multiset (Fin (ρ.1 + 1))),
        (a ×ˢ b).map (fun p ↦ μ p.1 p.2) = a.bind (fun i ↦ b.map (μ i)) := fun a b ↦ by
      induction a using Multiset.induction_on with
      | empty => simp | cons _ _ ih => simp [Multiset.cons_product, ih]
    rw [hprod]; simp only [← hμ]; exact le_rfl
  let B : ℝ := ((F 0).roots.map (‖·‖)).sum + 1
  have hB : ∀ w ∈ (F 0).roots, ‖w‖ < B := fun w hw ↦ by
    have := Multiset.single_le_sum (fun _ hr ↦ by
      obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hr; positivity) ‖w‖ (Multiset.mem_map_of_mem _ hw)
    linarith
  have hrel_ext : ∀ {R : ℂ → ℂ → Prop} {m₂ : Multiset ℂ}, (F 0).roots.Rel R m₂ →
      ∃ g : Fin (s ρ) → Fin (ρ.1 + 1) → ℂ,
        (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).val.map (fun p ↦ g p.1 p.2) ≤ m₂ ∧
        ∀ i j, R (μ i j) (g i j) := by
    intro R m₂ hrel
    have haux : ∀ (L : List (Fin (s ρ) × Fin (ρ.1 + 1))) (a b : Multiset ℂ), L.Nodup →
        Multiset.ofList (L.map fun p ↦ μ p.1 p.2) ≤ a → a.Rel R b →
        ∃ g : Fin (s ρ) × Fin (ρ.1 + 1) → ℂ, Multiset.ofList (L.map g) ≤ b ∧
          ∀ p ∈ L, R (μ p.1 p.2) (g p) := fun L ↦ by
      induction L with
      | nil => exact fun _ _ _ _ _ ↦ ⟨fun p ↦ μ p.1 p.2, Multiset.zero_le _, by simp⟩
      | cons x xs ih =>
        intro a b hL hle' hr'; obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hL
        have hmem_a : μ x.1 x.2 ∈ a :=
          Multiset.mem_of_le hle' (Multiset.mem_coe.mpr (List.mem_cons_self ..))
        obtain ⟨a', rfl⟩ := Multiset.exists_cons_of_mem hmem_a
        obtain ⟨y, b', hxy, hr'', rfl⟩ := Multiset.rel_cons_left.mp hr'
        obtain ⟨g₀, hg₀_le, hg₀_R⟩ := ih a' b' hxs ((Multiset.cons_le_cons_iff _).mp (by
          simpa [List.map_cons, Multiset.cons_coe] using hle')) hr''
        refine ⟨fun p ↦ if p = x then y else g₀ p, ?_, fun p hp ↦ ?_⟩
        · have hm := List.map_congr_left (l := xs) (f := fun p ↦ if p = x then y else g₀ p)
            (g := g₀) fun p hp ↦ by simp [ne_of_mem_of_not_mem hp hx]
          simpa [List.map_cons, hm, Multiset.cons_coe] using Multiset.cons_le_cons y hg₀_le
        · rcases List.mem_cons.mp hp with rfl | hp'
          · simp [hxy]
          · simp [ne_of_mem_of_not_mem hp' hx, hg₀_R p hp']
    let Uv := (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).val
    have hL : Multiset.ofList Uv.toList = Uv := Multiset.coe_toList Uv
    obtain ⟨g, hgle, hgR⟩ := haux Uv.toList (F 0).roots m₂
      (Multiset.coe_nodup.mp (by rw [hL]; exact (Finset.univ : Finset _).nodup))
      (by simpa [← Multiset.map_coe, hL] using hμ_le) hrel
    exact ⟨fun i j ↦ g (i, j), by simpa [← Multiset.map_coe, hL] using hgle,
      fun i j ↦ hgR (i, j) (Multiset.mem_coe.mp (by rw [hL]; exact Finset.mem_univ (i, j)))⟩
  let Pclose (m : ℕ) (z : ℂ) : Prop := ∃ g : Fin (s ρ) → Fin (ρ.1 + 1) → ℂ,
    (Finset.univ : Finset (Fin (s ρ) × Fin (ρ.1 + 1))).val.map (fun p ↦ g p.1 p.2) ≤
      (F z).roots ∧ ∀ i j, ‖μ i j - g i j‖ < 1 / (m + 1 : ℝ)
  have hr_ex : ∀ m : ℕ, ∃ r > 0, ∀ z : ℂ, ‖z‖ < r → Pclose m z := fun m ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_rel_roots_filter_norm_lt_of_continuousAt (fun d hd ↦ (hF_an d hd).continuousAt)
        hF_deg hF0_ne hB (ε := 1 / (m + 1 : ℝ)) (by positivity))
    refine ⟨r, hr, fun z hz ↦ ?_⟩
    obtain ⟨g, hgle, hgd⟩ := hrel_ext (hball (by simpa [dist_zero_right] using hz))
    exact ⟨g, hgle.trans (Multiset.filter_le _ _), hgd⟩
  choose rad hrad_pos hrad using hr_ex
  let S (z : ℂ) : Finset ℕ := (Finset.range (Nat.ceil (1 / ‖z‖) + 1)).filter fun m ↦ Pclose m z
  let gChoice (z : ℂ) := if hS : (S z).Nonempty then
    Classical.choose (Finset.mem_filter.mp (Finset.max'_mem (S z) hS)).2 else μ
  have hgSpec : ∀ z (hS : (S z).Nonempty), (Finset.univ : Finset _).val.map
      (fun p : Fin (s ρ) × Fin (ρ.1 + 1) ↦ gChoice z p.1 p.2) ≤ (F z).roots ∧
      ∀ i j, ‖μ i j - gChoice z i j‖ < 1 / ((S z).max' hS + 1 : ℝ) := fun z hS ↦ by
    simp only [gChoice, hS, ↓reduceDIte]
    exact Classical.choose_spec (Finset.mem_filter.mp (Finset.max'_mem (S z) hS)).2
  let zof (t : ℝ) : ℂ := ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)
  let lam (i : Fin (s ρ)) (j : Fin (ρ.1 + 1)) (t : ℝ) := lam₀ + zof t * gChoice (zof t) i j
  have htend_z : Tendsto zof (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zof, Nat.cast_add_one] using Complex.tendsto_rpow_inv_nhdsGT (ρ.1 + 1)
  refine ⟨lam, ?_, fun i j ↦ Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, htend_z.eventually (Metric.ball_mem_nhds 0 (hrad_pos 0)),
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).eventually hP_ev]
      with t (ht : 0 < t) hzt hRic
    obtain ⟨hg_le, -⟩ := hgSpec (zof t) ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hrad 0 (zof t) (by simpa [dist_zero_right] using hzt)⟩⟩
    have hz_ne : zof t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
    have hpow : (zof t) ^ (ρ.1 + 1) = (t : ℂ) := by
      simpa [zof, Nat.cast_add_one] using rpow_inv_pow_succ ht.le (ρ.1 + 1)
    have hmap_le := Multiset.map_le_map (f := fun w ↦ lam₀ + zof t * w) hg_le
    rw [Multiset.map_map, roots_pencilCharPoly_hatPencil_map Ξ Ξc D ρ M lam₀ hz_ne,
      hpow] at hmap_le
    rw [show (t : ℝ) • D = (t : ℂ) • D from by ext _ _; simp [Complex.real_smul],
      charpoly_eq_mul_of_bijective hRic.2.2 hRic.1,
      roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)]
    exact hmap_le.trans (le_add_of_le_of_nonneg le_rfl (Multiset.zero_le _))
  · obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [self_mem_nhdsWithin,
      htend_z.eventually (Metric.ball_mem_nhds 0 (hrad_pos m₀)),
      htend_z.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / (m₀ + 1 : ℝ)))]
      with t (ht : 0 < t) hz1 hz2
    have hnp : 0 < ‖zof t‖ := by
      simp [zof, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        Real.rpow_pos_of_pos ht _]
    have hz2' : ‖zof t‖ < 1 / (m₀ + 1 : ℝ) := by simpa [dist_zero_right] using hz2
    have hm_ceil : m₀ ≤ Nat.ceil (1 / ‖zof t‖) := by
      have : (m₀ : ℝ) + 1 < 1 / ‖zof t‖ := by
        rw [lt_div_iff₀ hnp]; rw [lt_div_iff₀ (by positivity)] at hz2'; linarith
      exact_mod_cast (by linarith : (m₀ : ℝ) ≤ _).trans (Nat.le_ceil _)
    have hm_mem : m₀ ∈ S (zof t) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hrad m₀ (zof t) (by simpa [dist_zero_right] using hz1)⟩
    have hdist : ‖gChoice (zof t) i j - μ i j‖ ≤ ε := by
      rw [norm_sub_rev]; have h1 := (hgSpec (zof t) ⟨m₀, hm_mem⟩).2 i j
      have hle_max : (m₀ : ℝ) + 1 ≤ ((S (zof t)).max' ⟨m₀, hm_mem⟩ : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Finset.le_max' _ _ hm_mem)
      have h2 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m₀ + 1) hle_max
      linarith
    calc ‖lam i j t - (lam₀ + zof t * μ i j)‖ = ‖zof t‖ * ‖gChoice (zof t) i j - μ i j‖ := by
          rw [← norm_mul]; congr 1; simp [lam]; ring
      _ ≤ ‖zof t‖ * ε := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ = ε * ‖t ^ ((ρ.1 + 1 : ℝ)⁻¹)‖ := by
          rw [mul_comm]; simp [zof, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]

/-- When `γ` is a simple root of `pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)` with
`μ ^ (ρ.1 + 1) = γ` and `ρ.1 = 0 ∨ γ ≠ 0`, `A + t • D` admits an eigenvalue branch near `0`
represented by a convergent `t ^ (1 / (ρ.1 + 1))`-Puiseux series. -/
theorem theorem_1a_simple_puiseux {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ γ μ : ℂ} {ρ : Fin k}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂) (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hsimple : (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).rootMultiplicity γ = 1)
    (hμ : μ ^ (ρ.1 + 1) = γ) (hnd : ρ.1 = 0 ∨ γ ≠ 0) :
    ∃ (lam : ℝ → ℂ) (τ : ℕ → ℂ) (r : ℝ), 0 < r ∧
      (∀ t : ℝ, 0 < t → t < r → (A + t • D).charpoly.IsRoot (lam t)) ∧
      ∀ t : ℝ, 0 < t → t < r →
        HasSum (fun l ↦ ((t ^ (((l + 2 : ℕ) : ℝ) / (ρ.1 + 1 : ℝ)) : ℝ) : ℂ) * τ l)
          (lam t - lam₀ - ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ) * μ) := by
  obtain ⟨P, -, -, -, hMz0, hP_ev, hF_an, hF_deg⟩ :=
    exists_riccati_hatPencil_data (D := D) ρ hBij hA hSpec
  let M := fun t ↦ jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t
  obtain ⟨μhat, hμhat_an, hμhat0, hμhat_root, -, -⟩ :=
    exists_analyticAt_root_of_rootMultiplicity_eq_one hF_an hF_deg
      (rootMultiplicity_hatPencil_zero_eq_one hMz0 hWSucc hsimple hμ hnd)
  let f : ℂ → ℂ := fun z ↦ lam₀ + z * μhat z
  have hf_an : AnalyticAt ℂ f 0 := analyticAt_const.add (analyticAt_id.mul hμhat_an)
  have hderiv_f : deriv f 0 = μ := by
    simpa [f, hμhat0] using
      (((hasDerivAt_id (0 : ℂ)).mul hμhat_an.differentiableAt.hasDerivAt).const_add lam₀).deriv
  obtain ⟨c, r₁, hr₁_pos, hsum⟩ := Complex.analyticAt_rpow_sub_linear_hasSum (ρ.1 + 1) hf_an
  have htend_z : Tendsto (fun t : ℝ ↦ ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Nat.cast_add_one] using Complex.tendsto_rpow_inv_nhdsGT (ρ.1 + 1)
  have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, (A + t • D).charpoly.IsRoot
      (f ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin, htend_z.eventually hμhat_root,
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).eventually hP_ev]
      with t (ht : 0 < t) hz_root hRic
    let z : ℂ := ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ)
    have hpow : z ^ (ρ.1 + 1) = (t : ℂ) := by
      simpa [z, Nat.cast_add_one] using rpow_inv_pow_succ ht.le (ρ.1 + 1)
    obtain ⟨c₀, hc₀, hpoly⟩ := pencilCharPoly_hatPencil_eq_C_mul_comp Ξ Ξc D ρ M lam₀
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne')
    have hroot_A₁ : (lam₀ • 1 + jordanNilp s + (t : ℂ) • M t).charpoly.IsRoot (f z) := by
      have hev0 := congrArg (eval (μhat z)) hpoly
      simp only [IsRoot, eval_mul, eval_C, eval_comp, eval_add, eval_X] at hz_root hev0 ⊢
      rw [hz_root, hpow] at hev0; exact (mul_eq_zero.mp hev0.symm).resolve_left hc₀
    rw [show (t : ℝ) • D = (t : ℂ) • D from by ext _ _; simp [Complex.real_smul],
      charpoly_eq_mul_of_bijective hRic.2.2 hRic.1, IsRoot, eval_mul, hroot_A₁.eq_zero, zero_mul]
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.mp hev_t
  refine ⟨fun t ↦ f ((t ^ ((ρ.1 + 1 : ℝ)⁻¹) : ℝ) : ℂ), fun l ↦ c (l + 2), min r₁ r₂,
    lt_min hr₁_pos hr₂_pos, fun t ht0 htr ↦ hr₂ ⟨by
      simpa [Real.dist_eq, abs_of_pos ht0] using htr.trans_le (min_le_right _ _), ht0⟩,
    fun t ht0 htr ↦ by
      simpa [f, hderiv_f, smul_eq_mul, Nat.cast_add_one] using
        hsum t ht0 (htr.trans_le (min_le_left _ _))⟩

/-! ### 3. Counterexample for simple zero eigenvalue (`γ = 0`, `ρ.1 + 1 ≥ 2`) -/

private lemma erratum_ofScalars_analytic {τ : ℕ → ℂ} {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hs : Summable fun l : ℕ ↦ ((z₀ ^ 2 : ℝ) ^ l : ℂ) * τ l) :
    AnalyticAt ℂ (fun w : ℂ ↦ w ^ 4 * (FormalMultilinearSeries.ofScalars ℂ τ).sum (w ^ 2)) 0 ∧
      ∀ w : ℂ, ‖w‖ < z₀ → HasSum (fun l : ℕ ↦ w ^ (2 * (l + 2)) * τ l)
        (w ^ 4 * (FormalMultilinearSeries.ofScalars ℂ τ).sum (w ^ 2)) := by
  let S := FormalMultilinearSeries.ofScalars ℂ τ; let r₀ : ℝ≥0 := ⟨z₀ ^ 2, sq_nonneg z₀⟩
  have hle_rad : (r₀ : ℝ≥0∞) ≤ S.radius := S.le_radius_of_tendsto (l := 0) (r := r₀) <|
    (tendsto_norm_zero.comp hs.tendsto_atTop_zero).congr fun l ↦ by
      dsimp only [Function.comp_apply, S]
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg z₀), mul_comm]; rfl
  have hpow := S.hasFPowerSeriesOnBall (lt_of_lt_of_le
    (by rw [ENNReal.coe_pos, ← NNReal.coe_pos]; exact sq_pos_of_pos hz₀) hle_rad)
  refine ⟨(analyticAt_id.pow 4).mul (hpow.analyticAt.comp_of_eq (analyticAt_id.pow 2) (by simp)),
    fun w hw ↦ ?_⟩
  have hw2 : w ^ 2 ∈ Metric.eball (0 : ℂ) S.radius := by
    rw [Metric.mem_eball, edist_zero_right]; refine lt_of_lt_of_le ?_ hle_rad
    rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, norm_pow]; change ‖w‖ ^ 2 < z₀ ^ 2
    exact sq_lt_sq' (by linarith [norm_nonneg w]) hw
  have hsum := (hpow.hasSum hw2).mul_left (w ^ 4); rw [zero_add] at hsum
  convert hsum using 1; funext l
  simp only [S, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul]
  rw [show 2 * (l + 2) = 4 + 2 * l by omega, pow_add]; ring

private lemma erratum_rpow_six_div_three {z : ℝ} (hz : 0 ≤ z) (l : ℕ) :
    (((z ^ 6) ^ (((l + 2 : ℕ) : ℝ) / 3) : ℝ) : ℂ) = (z : ℂ) ^ (2 * (l + 2)) := by
  rw [show (z ^ 6) ^ (((l + 2 : ℕ) : ℝ) / 3) = z ^ (2 * (l + 2)) from by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz,
      show ((6 : ℕ) : ℝ) * (((l + 2 : ℕ) : ℝ) / 3) = ((2 * (l + 2) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast], Complex.ofReal_pow]

private lemma erratum_not_eventually_eq_cube (g : ℂ → ℂ) (hg_even : ∀ w, g (-w) = g w)
    (c : ℂ) (hc : c ≠ 0) : ¬ (fun w ↦ g w - c * w ^ 3) =ᶠ[𝓝 (0 : ℂ)] 0 := by
  intro h0; obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h0
  let w : ℂ := ((min δ 1 / 2 : ℝ) : ℂ); have hw_pos : 0 < min δ 1 / 2 := by positivity
  have hw_lt : dist w 0 < δ := by
    simp only [w, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    linarith [min_le_left δ 1]
  have hneg : dist (-w) 0 < δ := by simpa [dist_zero_right, norm_neg] using hw_lt
  have h2 := sub_eq_zero.mp (hball hneg)
  have hodd : c * w ^ 3 = c * (-w) ^ 3 :=
    (sub_eq_zero.mp (hball hw_lt)).symm.trans ((hg_even w).symm.trans h2)
  exact mul_ne_zero (mul_ne_zero two_ne_zero hc)
    (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hw_pos.ne')) (by linear_combination hodd)

/-- For `k = 3`, `s = ![0, 0, 1]`, `ρ = 2` (block size `3`), `A = jordanNilp s`, and `D = e_{1,0}`,
`γ = 0` is a simple root (`rootMultiplicity = 1`) of `(jordanPenU s ρ, jordanW Ξ Ξc D ρ)` and
`(A + t • D).charpoly = X * (X ^ 2 - C t)`, yet there do not exist three `t ^ (1 / 3)`-Puiseux
series tracking the three eigenvalues of `A + t • D` on `(0, r)`. -/
theorem erratum_1_simple_zero_puiseux_counterexample :
    let s : Fin 3 → ℕ := ![0, 0, 1]
    let ρ : Fin 3 := 2
    let Ξ : Matrix (JordanIdx s) (JordanIdx s) ℂ := 1
    let Ξc : Matrix (JordanIdx s) (Fin 0) ℂ := 0
    let A₂₂ : Matrix (Fin 0) (Fin 0) ℂ := 0
    let A : Matrix (JordanIdx s) (JordanIdx s) ℂ := jordanNilp s
    let D : Matrix (JordanIdx s) (JordanIdx s) ℂ := Matrix.of fun p q ↦
      if p.2.1.1 = 1 ∧ q.2.1.1 = 0 then 1 else 0
    let lam₀ : ℂ := 0
    Function.Bijective (fromCols Ξ Ξc).toLin' ∧
      A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂ ∧
      lam₀ ∉ spectrum ℂ A₂₂ ∧ IsUnit (jordanWSucc Ξ Ξc D ρ) ∧
      (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).rootMultiplicity 0 = 1 ∧
      (0 : ℂ) ^ (ρ.1 + 1) = 0 ∧ (∀ t : ℂ, (A + t • D).charpoly = X * (X ^ 2 - C t)) ∧
      ¬ ∃ (lam : Fin 3 → ℝ → ℂ) (τ : Fin 3 → ℕ → ℂ) (r : ℝ),
        0 < r ∧ (∀ t : ℝ, 0 < t → t < r →
          (Finset.univ : Finset (Fin 3)).val.map (fun j ↦ lam j t) ≤ (A + t • D).charpoly.roots) ∧
        (∀ j : Fin 3, ∀ t : ℝ, 0 < t → t < r →
          HasSum (fun l : ℕ ↦ ((t ^ (((l + 2 : ℕ) : ℝ) / 3) : ℝ) : ℂ) * τ j l) (lam j t)) := by
  intro s ρ Ξ Ξc A₂₂ A D lam₀
  have hBij : Function.Bijective (fromCols Ξ Ξc).toLin' :=
    ⟨fun _ _ h ↦ by ext (p | p); exacts [by simpa [Ξ, Ξc] using congrFun h p, p.elim0],
      fun y ↦ ⟨Sum.elim y Fin.elim0, by ext _; simp [Ξ, Ξc]⟩⟩
  have hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂ := by
    ext p (q | q)
    · simp only [A, Ξ, Ξc, lam₀, Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inl,
        Matrix.one_apply, zero_smul, zero_add, fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single q (fun _ _ h ↦ by simp [h]) (by simp),
        Finset.sum_eq_single p (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
    · exact q.elim0
  have hSig : jordanSigma Ξ Ξc = 1 := by
    have hinv : jordanInv Ξ Ξc = fromRows 1 0 := by
      have h1 : fromCols Ξ Ξc * fromRows (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ)
          (0 : Matrix (Fin 0) (JordanIdx s) ℂ) = 1 := by
        ext _ _; simp [Ξ, Ξc, Matrix.mul_apply, Matrix.one_apply]
      calc jordanInv Ξ Ξc = jordanInv Ξ Ξc * 1 := (Matrix.mul_one _).symm
        _ = jordanInv Ξ Ξc * (fromCols Ξ Ξc * fromRows 1 0) := by rw [h1]
        _ = (jordanInv Ξ Ξc * fromCols Ξ Ξc) * fromRows 1 0 := (Matrix.mul_assoc ..).symm
        _ = fromRows 1 0 := by rw [jordanInv_mul_fromCols hBij, Matrix.one_mul]
    ext i j; by_cases hij : i = j <;> simp [jordanSigma_apply, hinv, Matrix.one_apply, hij, eq_comm]
  have hW0 : jordanW Ξ Ξc D ρ = 0 := by
    ext p _; simp only [jordanW_apply, jordanB_apply, jordanD11_def, hSig, Ξ, Matrix.zero_apply]
    simp [D, show p.1.1 = 2 by have := p.1.2; have := p.1.1.isLt; omega]
  have hPenU : jordanPenU s ρ = 1 := by
    ext p q
    have hp : p.1.1 = ρ := Fin.ext (by have := p.1.2; have := p.1.1.isLt; simp [ρ] at *; omega)
    have hq : q.1.1 = ρ := Fin.ext (by have := q.1.2; have := q.1.1.isLt; simp [ρ] at *; omega)
    simp only [jordanPenU_apply, hp, hq, true_and, Matrix.one_apply]
    by_cases hpq : p = q; · subst hpq; simp
    · simp [hpq, show (p.2 : ℕ) ≠ (q.2 : ℕ) from fun h ↦ hpq (by
        rcases p with ⟨⟨_, _⟩, _⟩; rcases q with ⟨⟨_, _⟩, _⟩
        cases hp.trans hq.symm; exact Sigma.ext rfl (heq_of_eq (Fin.ext h)))]
  have hmult : (pencilCharPoly (jordanPenU s ρ) (jordanW Ξ Ξc D ρ)).rootMultiplicity 0 = 1 := by
    have hcard : Fintype.card (TailTopIdx s ρ) = 1 := Fintype.card_eq_one_iff.mpr
      ⟨⟨⟨ρ, le_rfl⟩, ⟨0, by simp [s, ρ]⟩⟩, fun ⟨⟨j, _⟩, u⟩ ↦ by
        obtain rfl : j = ρ := Fin.ext (by have := j.isLt; simp [ρ] at *; omega)
        obtain rfl : u = ⟨0, by simp [s, ρ]⟩ :=
          Fin.ext (by have := u.isLt; simp [s, ρ] at *; omega)
        rfl⟩
    rw [hPenU, hW0, pencilCharPoly_one, charpoly_zero, hcard, pow_one,
      show (X : ℂ[X]) = X - C 0 by simp, rootMultiplicity_X_sub_C_self]
  let e3 : Fin 3 ≃ JordanIdx s :=
    ⟨fun i ↦ match i with
      | 0 => ⟨2, 0, ⟨0, by simp [s]⟩⟩
      | 1 => ⟨2, 1, ⟨0, by simp [s]⟩⟩
      | 2 => ⟨2, 2, ⟨0, by simp [s]⟩⟩,
      fun p ↦ ⟨p.2.1.1, by have := p.2.1.isLt; have := p.1.isLt; omega⟩,
      fun i ↦ by fin_cases i <;> rfl, fun ⟨j, l, u⟩ ↦ by
        fin_cases j; · exact absurd u.isLt (by simp [s])
        · exact absurd u.isLt (by simp [s])
        · fin_cases l <;>
            · obtain rfl : u = ⟨0, by simp [s]⟩ :=
                Fin.ext (by have := u.isLt; simp [s] at *; omega)
              rfl⟩
  have hchar : ∀ t : ℂ, (A + t • D).charpoly = X * (X ^ 2 - C t) := fun t ↦ by
    rw [← pencilCharPoly_one, show pencilCharPoly 1 (A + t • D) =
        pencilCharPoly ((1 : Matrix _ _ ℂ).submatrix e3 e3) ((A + t • D).submatrix e3 e3) from by
      simp only [pencilCharPoly_def]; rw [← det_submatrix_equiv_self e3]; rfl,
      show (1 : Matrix (JordanIdx s) _ ℂ).submatrix e3 e3 = 1 from by
        ext _ _; simp [Matrix.one_apply],
      pencilCharPoly_one, Matrix.charpoly, det_fin_three]
    simp only [charmatrix, Matrix.sub_apply, scalar_apply, A, D, e3, Fin.isValue]; norm_num; ring
  have hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ) :=
    (isUnit_jordanWSucc_iff Ξ Ξc D ρ).mpr fun h ↦ absurd h (by decide)
  refine ⟨hBij, hA, fun h ↦ h (isUnit_of_subsingleton _), hWSucc, hmult, by simp [ρ], hchar, ?_⟩
  rintro ⟨lam, τ, r, hr_pos, hroots_le, hsum_all⟩
  let z₀ : ℝ := min (1 / 2) ((r / 2) ^ (1 / 6 : ℝ))
  have hz₀_pos : 0 < z₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (half_pos hr_pos) _)
  have hz₀_pow : z₀ ^ 6 < r := by
    have h1 := pow_le_pow_left₀ hz₀_pos.le (min_le_right (1 / 2) ((r / 2) ^ (1 / 6 : ℝ))) 6
    have h2 : ((r / 2) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = r / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hr_pos).le]; norm_num
    linarith
  have hzero_j : ∀ j : Fin 3, ∃ g : ℂ → ℂ,
      (∀ z : ℝ, 0 < z → z < z₀ → g z = lam j (z ^ 6)) ∧ g =ᶠ[𝓝 (0 : ℂ)] 0 := fun j ↦ by
    have hs : Summable fun l : ℕ ↦ ((z₀ ^ 2 : ℝ) ^ l : ℂ) * τ j l :=
      ((hsum_all j (z₀ ^ 6) (pow_pos hz₀_pos 6) hz₀_pow).summable.mul_left
        ((z₀ : ℂ) ^ 4)⁻¹).congr fun l ↦ by
          rw [erratum_rpow_six_div_three hz₀_pos.le l, show 2 * (l + 2) = 4 + 2 * l by omega,
            pow_add, pow_mul, Complex.ofReal_pow, ← mul_assoc _ _ (τ j l),
            ← mul_assoc ((z₀ : ℂ) ^ 4)⁻¹,
            inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz₀_pos.ne')), one_mul]
    obtain ⟨hg_an, hg_sum⟩ := erratum_ofScalars_analytic hz₀_pos hs
    let g : ℂ → ℂ := fun w ↦ w ^ 4 * (FormalMultilinearSeries.ofScalars ℂ (τ j)).sum (w ^ 2)
    have hg_even : ∀ w : ℂ, g (-w) = g w := fun _ ↦ by
      dsimp [g]; simp only [even_two, Even.neg_pow, show Even 4 by decide]
    have hg_eq : ∀ z : ℝ, 0 < z → z < z₀ → g z = lam j (z ^ 6) := fun z hz hzz₀ ↦ by
      have h1 := hg_sum (z : ℂ)
        (by simpa [Complex.norm_real, Real.norm_of_nonneg hz.le] using hzz₀)
      rw [show (fun l ↦ (z : ℂ) ^ (2 * (l + 2)) * τ j l) =
        fun l ↦ (((z ^ 6) ^ (((l + 2 : ℕ) : ℝ) / 3) : ℝ) : ℂ) * τ j l from
        funext fun l ↦ congrArg (· * τ j l) (erratum_rpow_six_div_three hz.le l).symm] at h1
      exact h1.unique (hsum_all j (z ^ 6) (pow_pos hz 6)
        ((pow_lt_pow_left₀ hzz₀ hz.le (by norm_num)).trans hz₀_pow))
    rcases hg_an.eventually_eq_zero_or_eventually_ne_zero with hg0 | hg_ne
    · exact ⟨g, hg_eq, hg0⟩
    · exfalso
      have hsub_ne := (hg_an.sub (analyticAt_id.pow 3)).eventually_eq_zero_or_eventually_ne_zero
        |>.resolve_left (by
          rw [show (g - id ^ 3 : ℂ → ℂ) = fun w ↦ g w - 1 * w ^ 3 from by ext _; simp]
          exact erratum_not_eventually_eq_cube g hg_even 1 one_ne_zero)
      have hadd_ne := (hg_an.add (analyticAt_id.pow 3)).eventually_eq_zero_or_eventually_ne_zero
        |>.resolve_left (by
          rw [show (g + id ^ 3 : ℂ → ℂ) = fun w ↦ g w - (-1) * w ^ 3 from by
            ext _; simp [sub_neg_eq_add]]
          exact erratum_not_eventually_eq_cube g hg_even (-1) (neg_ne_zero.mpr one_ne_zero))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hg_ne.and (hsub_ne.and hadd_ne)))
      let z : ℝ := min (z₀ / 2) (δ / 2)
      have hz_pos : 0 < z := lt_min (half_pos hz₀_pos) (half_pos hδ)
      have hz_lt_z0 : z < z₀ := (min_le_left _ _).trans_lt (half_lt_self hz₀_pos)
      obtain ⟨h1, h2, h3⟩ := hball (by
        simp only [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ))
        (Complex.ofReal_ne_zero.mpr hz_pos.ne')
      have hmem := Multiset.mem_of_le (hroots_le (z ^ 6) (pow_pos hz_pos 6)
        ((pow_lt_pow_left₀ hz_lt_z0 hz_pos.le (by norm_num)).trans hz₀_pow))
        (Multiset.mem_map_of_mem _ (Finset.mem_univ j))
      rw [show (z ^ 6 : ℝ) • D = ((z ^ 6 : ℝ) : ℂ) • D from by ext _ _; simp [Complex.real_smul],
        hchar] at hmem
      have hrt := (mem_roots (mul_ne_zero X_ne_zero
        (monic_X_pow_sub_C _ (by norm_num)).ne_zero)).mp hmem
      rw [← hg_eq z hz_pos hz_lt_z0] at hrt
      simp only [IsRoot, eval_mul, eval_X, eval_sub, eval_pow, eval_C] at hrt
      rw [show g z * ((g z) ^ 2 - ((z ^ 6 : ℝ) : ℂ)) =
        g z * (g z - (z : ℂ) ^ 3) * (g z + (z : ℂ) ^ 3) by push_cast; ring,
        mul_eq_zero, mul_eq_zero] at hrt
      rcases hrt with (c1 | c2) | c3; exacts [h1 c1, h2 c2, h3 c3]
  choose g hg_eq hg0 using hzero_j
  have htend_c : Tendsto (fun z : ℝ ↦ (z : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ_ev⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.eventually_all.mpr fun j ↦
    (htend_c.eventually (Metric.ball_mem_nhds 0 hz₀_pos)).and (htend_c.eventually (hg0 j)))
  let z : ℝ := min (z₀ / 2) (δ / 2)
  have hz_pos : 0 < z := lt_min (half_pos hz₀_pos) (half_pos hδ)
  have hz_lt_z0 : z < z₀ := (min_le_left _ _).trans_lt (half_lt_self hz₀_pos)
  have hz_lt_δ : z < δ := (min_le_right (z₀ / 2) (δ / 2)).trans_lt (half_lt_self hδ)
  have hlam0 : ∀ j : Fin 3, lam j (z ^ 6) = 0 := fun j ↦ by
    obtain ⟨-, hgz⟩ := hδ_ev ⟨by simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt_δ, hz_pos⟩ j
    change g j z = 0 at hgz; rw [← hg_eq j z hz_pos hz_lt_z0, hgz]
  have hcnt := Multiset.count_le_of_le (0 : ℂ) (hroots_le (z ^ 6) (pow_pos hz_pos 6)
    ((pow_lt_pow_left₀ hz_lt_z0 hz_pos.le (by norm_num)).trans hz₀_pow))
  rw [show (z ^ 6 : ℝ) • D = ((z ^ 6 : ℝ) : ℂ) • D from by ext _ _; simp [Complex.real_smul],
    hchar] at hcnt
  have hcard3 : ((Finset.univ : Finset (Fin 3)).val.map fun j ↦ lam j (z ^ 6)).count 0 = 3 := by
    rw [show ((Finset.univ : Finset (Fin 3)).val.map fun j ↦ lam j (z ^ 6)) =
      Multiset.replicate 3 0 by simp [hlam0, Fin.univ_def]; rfl]; simp
  have hne2 : (X : ℂ[X]) ^ 2 - C ((z ^ 6 : ℝ) : ℂ) ≠ 0 :=
    (monic_X_pow_sub_C _ (by norm_num)).ne_zero
  have hnot0 : (0 : ℂ) ∉ ((X : ℂ[X]) ^ 2 - C ((z ^ 6 : ℝ) : ℂ)).roots := fun h0 ↦ by
    have hrt := (mem_roots hne2).mp h0
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, neg_eq_zero, Complex.ofReal_eq_zero] at hrt
    exact (pow_pos hz_pos 6).ne' hrt
  rw [hcard3, roots_mul (mul_ne_zero X_ne_zero hne2), roots_X, Multiset.singleton_add,
    Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot0] at hcnt; omega

end Papers.arxiv_2311_12219
