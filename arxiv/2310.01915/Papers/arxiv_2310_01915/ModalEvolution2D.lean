module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Sattin, L. Salasnich, "Revisiting the
   Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems", arXiv:2310.01915
   (v2), https://arxiv.org/abs/2310.01915, DOI: https://doi.org/10.1016/j.physd.2024.134067.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01915.AdaptedFrame2D
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Modal Evolution, Real/Complex Splitting, and Amended TBD Criterion ($N = 2$)

Formalizes the remainder of Subsection 2.1 (`Eq:8`--`eq:d3`, `toda5.tex` lines 212--275) of
F. Sattin and L. Salasnich, *Revisiting the Toda-Brumer-Duff criterion for order-chaos transition
in dynamical systems* (`arXiv:2310.01915v2`), under standard Lean axioms.

## Main declarations

- `exists_real_eigenvalue_projectedMatrixW`, `exists_unit_real_eigenvector_projectedMatrixW`,
  `cubic_root_conjugate_splitting`: real eigenvalue $\Lambda_R$, unit real eigenvector
  $\mathbf{w}_R$, and complex-conjugate vs. real splitting of $\chi_{\hat{\mathbf{W}}}$
  (`toda5.tex:235`).
- `modalExpansion2D`, `hasDerivAt_modalExpansion2D`: repaired modal solution of
  $\dot{\bm{\alpha}}(t) = \hat{\mathbf{W}}\bm{\alpha}(t)$ (`Eq:8`) with biorthogonal/basis
  coordinates $\chi$ satisfying $\bm{\alpha}_0 = \sum_i \chi_i \mathbf{w}^{(i)}$.
- `erratum_eq8_nonorthogonal_counterexample`, `erratum_three_real_eigenvalues_counterexample`:
  genuine phase-space counterexamples for `Eq:8` and `toda5.tex:235`.
- `complexModalVec`, `complexModalVec_eq_real_trig`, `hasDerivAt_complexModalVec`: conjugate-pair
  modal solution and trigonometric expansion (`Eq:8a`).
- `dominantMode2D`, `dominantMode2D_parallel`, `dominantMode2D_perp`,
  `tendsto_dominant_asymptotic`, `amendedTBDCondition`: parallel/transverse dilatation
  (`eq:d1`--`eq:d3`), asymptotic dominance, and amended Toda-Brumer-Duff criterion.

## Formalization notes

- `Eq:8` (`toda5.tex:215--218`): since $\hat{\mathbf{W}}$ is generically non-symmetric, its
  eigenvectors need not be mutually orthogonal, so replacing the modal coordinates $\chi_i$ by
  $\bm{\alpha}_0 \cdot \mathbf{w}^{(i)}$ fails $\bm{\alpha}(0) = \bm{\alpha}_0$; see
  `erratum_eq8_nonorthogonal_counterexample`.
- `toda5.tex:235`: a real cubic can have three distinct real roots rather than one real root
  and a non-real complex-conjugate pair; see `erratum_three_real_eigenvalues_counterexample`.
-/

namespace Papers.arxiv_2310_01915

open scoped InnerProductSpace Matrix Topology
open Polynomial

public section

/-! ### 1. Real Eigenvalue, Unit Eigenvector, and Cubic Splitting (`toda5.tex:235`) -/

/-- Any `3 × 3` real matrix has at least one real root of its characteristic polynomial. -/
theorem exists_real_root_charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ Λ : ℝ, M.charpoly.eval Λ = 0 := by
  obtain ⟨Λ, hΛ⟩ :=
    Polynomial.exists_real_root_of_cubic (-M.trace) (M.principalMinorSum 2) (-M.det)
  refine ⟨Λ, ?_⟩
  rw [Matrix.eval_charpoly_fin_three]
  linear_combination hΛ

/-- Any real root `Λ` of `M.charpoly` admits a unit-norm real eigenvector `w` in
`EuclideanSpace ℝ (Fin 3)` with `M *ᵥ w = Λ • w`. -/
theorem exists_unit_real_eigenvector_of_charpoly_eval_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    {Λ : ℝ} (hΛ : M.charpoly.eval Λ = 0) :
    ∃ w : Fin 3 → ℝ, ‖WithLp.toLp 2 w‖ = 1 ∧ (∑ i : Fin 3, w i ^ 2 = 1) ∧ M *ᵥ w = Λ • w := by
  have hdet_sub : (M - Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
    have hchar : (Matrix.scalar (Fin 3) Λ - M).det = 0 := by rwa [← Matrix.eval_charpoly]
    have hneg : M - Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ) = -(Matrix.scalar (Fin 3) Λ - M) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hij]
    rw [hneg, Matrix.det_neg, Fintype.card_fin, hchar]; ring
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_sub
  have hMv_eq : M *ᵥ v = Λ • v := by
    have hsub : M *ᵥ v - (Λ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hMv
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub; exact sub_eq_zero.mp hsub
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hu0 : u ≠ 0 := fun h ↦ hv0 (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let w : Fin 3 → ℝ := ‖u‖⁻¹ • v
  have hwnorm : ‖WithLp.toLp 2 w‖ = 1 := by
    change ‖‖u‖⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hwsum : ∑ i : Fin 3, w i ^ 2 = 1 := by
    have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ i : Fin 3, w i ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← hsq, hwnorm, one_pow]
  exact ⟨w, hwnorm, hwsum, by dsimp [w]; rw [Matrix.mulVec_smul, hMv_eq, smul_comm]⟩

/-- Existence of a real eigenvalue $\Lambda_R$ and nonzero real eigenvector for the projected
$3 \times 3$ variational matrix $\hat{\mathbf{W}}$ (`toda5.tex:235`). -/
theorem exists_real_eigenvalue_projectedMatrixW (vx vy px py vxx vxy vyy : ℝ) :
    ∃ ΛR : ℝ,
      (projectedMatrixW vx vy px py vxx vxy vyy).charpoly.eval ΛR = 0 ∧
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ projectedMatrixW vx vy px py vxx vxy vyy *ᵥ v = ΛR • v := by
  obtain ⟨ΛR, hΛR⟩ := exists_real_root_charpoly_fin_three (projectedMatrixW vx vy px py vxx vxy vyy)
  obtain ⟨wR, hwnorm, _, hwR⟩ := exists_unit_real_eigenvector_of_charpoly_eval_zero _ hΛR
  have hw0 : wR ≠ 0 := fun h ↦ by
    have : (WithLp.toLp 2 wR : EuclideanSpace ℝ (Fin 3)) = 0 := by ext i; simp [h]
    simp [this] at hwnorm
  exact ⟨ΛR, hΛR, wR, hw0, hwR⟩

/-- Existence of a real eigenvalue $\Lambda_R$ and unit-norm real eigenvector $\mathbf{w}_R$
for $\hat{\mathbf{W}}$ (`toda5.tex:235`). -/
theorem exists_unit_real_eigenvector_projectedMatrixW (vx vy px py vxx vxy vyy : ℝ) :
    ∃ (ΛR : ℝ) (wR : Fin 3 → ℝ),
      (projectedMatrixW vx vy px py vxx vxy vyy).charpoly.eval ΛR = 0 ∧
      ‖WithLp.toLp 2 wR‖ = 1 ∧ (∑ i : Fin 3, wR i ^ 2 = 1) ∧
      projectedMatrixW vx vy px py vxx vxy vyy *ᵥ wR = ΛR • wR := by
  obtain ⟨ΛR, hΛR⟩ := exists_real_root_charpoly_fin_three (projectedMatrixW vx vy px py vxx vxy vyy)
  obtain ⟨wR, hwnorm, hwsum, hwR⟩ := exists_unit_real_eigenvector_of_charpoly_eval_zero _ hΛR
  exact ⟨ΛR, wR, hΛR, hwnorm, hwsum, hwR⟩

/-- Real quadratic splitting over `ℂ`: any real quadratic `X^2 + p*X + q` splits over `ℂ` into
either two real roots or a non-real complex-conjugate pair. -/
private lemma real_quadratic_complex_splitting (p q : ℝ) :
    ∃ lam₂ lam₃ : ℂ,
      (X ^ 2 + C p * X + C q).map (algebraMap ℝ ℂ) = (X - C lam₂) * (X - C lam₃) ∧
      ((lam₂.im = 0 ∧ lam₃.im = 0) ∨ (lam₂.im ≠ 0 ∧ lam₃ = starRingEnd ℂ lam₂)) := by
  by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
  · let s : ℝ := Real.sqrt (p ^ 2 - 4 * q)
    have hs : s ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
    let r₂ : ℝ := (-p + s) / 2
    let r₃ : ℝ := (-p - s) / 2
    refine ⟨(r₂ : ℂ), (r₃ : ℂ), ?_, Or.inl ⟨Complex.ofReal_im r₂, Complex.ofReal_im r₃⟩⟩
    have hsum : (r₂ : ℂ) + (r₃ : ℂ) = -(p : ℂ) := by
      exact_mod_cast (by dsimp [r₂, r₃]; ring : r₂ + r₃ = -p)
    have hprod : (r₂ : ℂ) * (r₃ : ℂ) = (q : ℂ) := by
      exact_mod_cast (by dsimp [r₂, r₃]; linear_combination -(1 / 4 : ℝ) * hs : r₂ * r₃ = q)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    change X ^ 2 + C (p : ℂ) * X + C (q : ℂ) = (X - C (r₂ : ℂ)) * (X - C (r₃ : ℂ))
    rw [← neg_eq_iff_eq_neg.mpr hsum, ← hprod]
    simp only [map_neg, map_add, map_mul]; ring
  · have hpos : 0 < 4 * q - p ^ 2 := by linarith
    let ω : ℝ := Real.sqrt (4 * q - p ^ 2) / 2
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hpos) two_pos
    have hω_sq : ω ^ 2 = q - p ^ 2 / 4 := by dsimp [ω]; rw [div_pow, Real.sq_sqrt hpos.le]; ring
    let lam₂ : ℂ := ⟨-p / 2, ω⟩
    let lam₃ : ℂ := starRingEnd ℂ lam₂
    refine ⟨lam₂, lam₃, ?_, Or.inr ⟨hω_pos.ne', rfl⟩⟩
    have hsum : lam₂ + lam₃ = -(p : ℂ) := by
      apply Complex.ext <;> (dsimp [lam₂, lam₃]; ring)
    have hprod : lam₂ * lam₃ = (q : ℂ) := by
      apply Complex.ext
      · dsimp [lam₃]; rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        change (-p / 2) * (-p / 2) - ω * -ω = q
        linarith [show (-p / 2) * (-p / 2) - ω * -ω = p ^ 2 / 4 + ω ^ 2 by ring, hω_sq]
      · dsimp [lam₃]; rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        dsimp [lam₂]; ring
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    change X ^ 2 + C (p : ℂ) * X + C (q : ℂ) = (X - C lam₂) * (X - C lam₃)
    rw [← neg_eq_iff_eq_neg.mpr hsum, ← hprod]
    simp only [map_neg, map_add, map_mul]; ring

/-- **Cubic factorization & conjugate splitting (`toda5.tex:235`)**: given any `3 × 3` real
matrix `M` and real root `ΛR` of `M.charpoly`, dividing `M.charpoly.map (algebraMap ℝ ℂ)` by
`X - C (ΛR : ℂ)` yields a real-coefficient quadratic, so the remaining two complex roots
`lam₂, lam₃` are either both real or a non-real complex-conjugate pair
(`lam₃ = starRingEnd ℂ lam₂`). -/
theorem cubic_root_conjugate_splitting (M : Matrix (Fin 3) (Fin 3) ℝ) {ΛR : ℝ}
    (hΛ : M.charpoly.eval ΛR = 0) :
    ∃ (p q : ℝ) (lam₂ lam₃ : ℂ),
      (M.charpoly.map (algebraMap ℝ ℂ)) /ₘ (X - C (ΛR : ℂ)) =
        (X ^ 2 + C p * X + C q).map (algebraMap ℝ ℂ) ∧
      M.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (ΛR : ℂ)) * (X - C lam₂) * (X - C lam₃) ∧
      ((lam₂.im = 0 ∧ lam₃.im = 0) ∨ (lam₂.im ≠ 0 ∧ lam₃ = starRingEnd ℂ lam₂)) := by
  let a₁ : ℝ := -M.trace
  let a₂ : ℝ := M.principalMinorSum 2
  let a₃ : ℝ := -M.det
  have hchar : M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ := by
    rw [Matrix.charpoly_fin_three]; dsimp [a₁, a₂, a₃]; simp only [map_neg]; ring
  have hΛ_eq : ΛR ^ 3 + a₁ * ΛR ^ 2 + a₂ * ΛR + a₃ = 0 := by
    rw [Matrix.eval_charpoly_fin_three] at hΛ; dsimp [a₁, a₂, a₃]; linear_combination hΛ
  have hΛ_poly : (C ΛR : ℝ[X]) ^ 3 + C a₁ * (C ΛR) ^ 2 + C a₂ * (C ΛR) + C a₃ = 0 := by
    simp only [← map_pow, ← map_mul, ← map_add, hΛ_eq, map_zero]
  let p : ℝ := a₁ + ΛR
  let q : ℝ := a₂ + ΛR * (a₁ + ΛR)
  have hfacR : M.charpoly = (X - C ΛR) * (X ^ 2 + C p * X + C q) := by
    rw [hchar]; dsimp [p, q]
    simpa only [map_add, map_mul] using Polynomial.cubic_factor_of_root hΛ_poly X
  have hfacC : M.charpoly.map (algebraMap ℝ ℂ) =
      (X - C (ΛR : ℂ)) * (X ^ 2 + C p * X + C q).map (algebraMap ℝ ℂ) := by
    simpa [Polynomial.map_mul, Polynomial.map_sub] using
      congrArg (Polynomial.map (algebraMap ℝ ℂ)) hfacR
  have hdiv : (M.charpoly.map (algebraMap ℝ ℂ)) /ₘ (X - C (ΛR : ℂ)) =
      (X ^ 2 + C p * X + C q).map (algebraMap ℝ ℂ) := by
    rw [hfacC, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]
  obtain ⟨lam₂, lam₃, hquad, hsplit⟩ := real_quadratic_complex_splitting p q
  exact ⟨p, q, lam₂, lam₃, hdiv, by rw [hfacC, hquad, mul_assoc], hsplit⟩

/-! ### 2. Modal Expansion `Eq:8` and Errata Counterexamples (`Eq:8`, `toda5.tex:235`) -/

/-- Repaired real modal expansion $\bm{\alpha}(t) = \sum_{i=0}^{2} \chi_i e^{\mu_i t}
\mathbf{w}^{(i)}$ (`Eq:8`, `toda5.tex:215--218`), using modal coordinates $\chi_i$ rather than
the orthogonal projection $\bm{\alpha}_0 \cdot \mathbf{w}^{(i)}$. -/
noncomputable def modalExpansion2D (χ μ : Fin 3 → ℝ) (w : Fin 3 → (Fin 3 → ℝ)) (t : ℝ) :
    Fin 3 → ℝ :=
  ∑ i : Fin 3, (χ i * Real.exp (μ i * t)) • w i

theorem modalExpansion2D_def :
    modalExpansion2D = fun χ μ w t ↦ ∑ i : Fin 3, (χ i * Real.exp (μ i * t)) • w i := by rfl

theorem modalExpansion2D_apply (χ μ : Fin 3 → ℝ) (w : Fin 3 → (Fin 3 → ℝ)) (t : ℝ) :
    modalExpansion2D χ μ w t = ∑ i : Fin 3, (χ i * Real.exp (μ i * t)) • w i := by rfl

@[simp]
theorem modalExpansion2D_apply_coord (χ μ : Fin 3 → ℝ) (w : Fin 3 → (Fin 3 → ℝ))
    (t : ℝ) (k : Fin 3) :
    modalExpansion2D χ μ w t k = ∑ i : Fin 3, χ i * Real.exp (μ i * t) * w i k := by
  simp [modalExpansion2D_apply, Finset.sum_apply]

theorem modalExpansion2D_zero (χ μ : Fin 3 → ℝ) (w : Fin 3 → (Fin 3 → ℝ)) :
    modalExpansion2D χ μ w 0 = ∑ i : Fin 3, χ i • w i := by simp [modalExpansion2D_apply]

/-- When `∀ i, W *ᵥ w i = μ i • w i`, `modalExpansion2D χ μ w` solves the projected linear
variational ODE $\dot{\bm{\alpha}}(t) = \hat{\mathbf{W}} \bm{\alpha}(t)$ (`Eq:5.2a`, `Eq:8`),
and satisfies $\bm{\alpha}(0) = \bm{\alpha}_0$ whenever $\bm{\alpha}_0 = \sum_i \chi_i
\mathbf{w}^{(i)}$. -/
theorem hasDerivAt_modalExpansion2D {W : Matrix (Fin 3) (Fin 3) ℝ} (χ μ : Fin 3 → ℝ)
    {w : Fin 3 → (Fin 3 → ℝ)} (hw : ∀ i : Fin 3, W *ᵥ w i = μ i • w i) (t : ℝ) :
    HasDerivAt (modalExpansion2D χ μ w) (W *ᵥ modalExpansion2D χ μ w t) t := by
  have hsum :
      W *ᵥ modalExpansion2D χ μ w t =
        ∑ i : Fin 3, (χ i * Real.exp (μ i * t) * μ i) • w i := by
    rw [modalExpansion2D_apply, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hw i, smul_smul]
  rw [hsum]
  have hfun :
      modalExpansion2D χ μ w = fun s ↦ ∑ i : Fin 3, (χ i * Real.exp (μ i * s)) • w i := rfl
  rw [hfun]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ i * s)) (Real.exp (μ i * t) * μ i) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ μ i * s) (μ i) t := by
      simpa using (hasDerivAt_id t).const_mul (μ i)
    exact hlin.exp
  have hcoeff :
      HasDerivAt (fun s : ℝ ↦ χ i * Real.exp (μ i * s))
        (χ i * Real.exp (μ i * t) * μ i) t := by
    simpa only [mul_assoc] using hexp.const_mul (χ i)
  exact hcoeff.smul_const (w i)

private lemma witnessW_eq :
    projectedMatrixW 0 0 2 0 3 0 (-5) =
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 5, 0]] := by
  rw [projectedMatrixW_eq_inv_smul_scaled]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledProjectedMatrixW_apply]; norm_num

private lemma witnessW_charpoly :
    (projectedMatrixW 0 0 2 0 3 0 (-5)).charpoly = X ^ 3 - C 5 * X := by
  rw [witnessW_eq, Matrix.charpoly_fin_three]
  have htr : (Matrix.of ![![(0 : ℝ), 0, 0], ![0, 0, 1], ![0, 5, 0]]).trace = 0 := by
    rw [Matrix.trace_fin_three]; norm_num
  have hm2 : (Matrix.of ![![(0 : ℝ), 0, 0], ![0, 0, 1], ![0, 5, 0]]).principalMinorSum 2 = -5 := by
    rw [Matrix.principalMinorSum_two_fin_three]; norm_num
  have hdet : (Matrix.of ![![(0 : ℝ), 0, 0], ![0, 0, 1], ![0, 5, 0]]).det = 0 := by
    rw [Matrix.det_fin_three]; norm_num
  rw [htr, hm2, hdet]; simp only [map_zero, map_neg, zero_mul, sub_zero, neg_mul]; ring

private lemma witnessW_mulVec (v : Fin 3 → ℝ) :
    projectedMatrixW 0 0 2 0 3 0 (-5) *ᵥ v = ![0, v 2, 5 * v 1] := by
  rw [witnessW_eq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Erratum (`toda5.tex:235`, three real eigenvalues)**: at the genuine non-equilibrium
phase-space point `(vx, vy, px, py) = (0, 0, 2, 0)` with symmetric Hessian `(3, 0, -5)` (e.g.
from $V(x,y) = \frac{3}{2}x^2 - \frac{5}{2}y^2$), $\hat{\mathbf{W}}$ has three distinct real
eigenvalues $0, \sqrt{5}, -\sqrt{5}$ and zero non-real eigenvalues, refuting the literal claim at
`toda5.tex:235` that the remaining two roots of `Eq:7` are always non-real complex conjugates. -/
theorem erratum_three_real_eigenvalues_counterexample :
    let W := projectedMatrixW 0 0 2 0 3 0 (-5)
    W.charpoly.eval 0 = 0 ∧
    W.charpoly.eval (Real.sqrt 5) = 0 ∧
    W.charpoly.eval (-Real.sqrt 5) = 0 ∧
    (0 : ℝ) ≠ Real.sqrt 5 ∧ (0 : ℝ) ≠ -Real.sqrt 5 ∧ Real.sqrt 5 ≠ -Real.sqrt 5 ∧
    W.charpoly.map (algebraMap ℝ ℂ) =
      X * (X - C (Real.sqrt 5 : ℂ)) * (X - C ((-Real.sqrt 5 : ℝ) : ℂ)) ∧
    (∀ z : ℂ, Polynomial.aeval z W.charpoly = 0 → z.im = 0) := by
  intro W
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hchar : W.charpoly = X ^ 3 - C 5 * X := witnessW_charpoly
  have hmap : W.charpoly.map (algebraMap ℝ ℂ) =
      X * (X - C (Real.sqrt 5 : ℂ)) * (X - C ((-Real.sqrt 5 : ℝ) : ℂ)) := by
    rw [hchar]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C]
    have h5C : algebraMap ℝ ℂ 5 = (Real.sqrt 5 : ℂ) ^ 2 := by
      change (5 : ℂ) = (Real.sqrt 5 : ℂ) ^ 2; exact_mod_cast hsq5.symm
    rw [h5C, Polynomial.C_pow]; simp only [Complex.ofReal_neg, map_neg]; ring
  refine ⟨by rw [hchar]; simp, ?_, ?_, hpos5.ne, by linarith, by linarith, hmap, ?_⟩
  · rw [hchar]; simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X]; nlinarith [hsq5]
  · rw [hchar]; simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X]; nlinarith [hsq5]
  · intro z hz
    have heval : (W.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 := by
      rwa [Polynomial.eval_map_algebraMap]
    rw [hmap] at heval
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at heval
    rcases heval with (rfl | rfl) | rfl <;> simp

/-- **Erratum (`Eq:8`, `toda5.tex:215--218`, non-orthogonal eigenvectors)**: at the same genuine
phase-space point `(0, 0, 2, 0)` with Hessian `(3, 0, -5)` ($Q = 2 > 0$), for *any* choice of
unit eigenvectors `w 0, w 1, w 2` of `W = projectedMatrixW 0 0 2 0 3 0 (-5)` associated with
the distinct real eigenvalues $(0, \sqrt{5}, -\sqrt{5})$, the literal `Eq:8` projection
$\sum_i (\bm{\alpha}_0 \cdot \mathbf{w}^{(i)}) \mathbf{w}^{(i)}$ fails to reconstruct
$\bm{\alpha}_0 = (0, 1, 0)$ (having second coordinate $1/3 \ne 1$). -/
theorem erratum_eq8_nonorthogonal_counterexample :
    (0 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 ∨ (2 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 →
    ∀ w : Fin 3 → (Fin 3 → ℝ),
      (∀ i : Fin 3, ‖WithLp.toLp 2 (w i)‖ = 1) →
      projectedMatrixW 0 0 2 0 3 0 (-5) *ᵥ w 0 = (0 : ℝ) • w 0 →
      projectedMatrixW 0 0 2 0 3 0 (-5) *ᵥ w 1 = Real.sqrt 5 • w 1 →
      projectedMatrixW 0 0 2 0 3 0 (-5) *ᵥ w 2 = (-Real.sqrt 5) • w 2 →
      ∑ i : Fin 3, ((![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ w i) • w i ≠ ![0, 1, 0] := by
  intro _ w hw_norm hw0 hw1 hw2 heq
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsum_sq : ∀ i : Fin 3, w i 0 ^ 2 + w i 1 ^ 2 + w i 2 ^ 2 = 1 := fun i ↦ by
    have h := congrArg (· ^ 2) (hw_norm i)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
      one_pow] at h
    linarith
  have hw0_1 : w 0 1 = 0 := by
    have h := congrFun hw0 2; rw [witnessW_mulVec] at h
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
      smul_eq_mul, zero_mul] at h
    linarith
  have hw1_0 : w 1 0 = 0 := by
    have h := congrFun hw1 0; rw [witnessW_mulVec] at h
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero hpos5.ne' h.symm
  have hw1_2 : w 1 2 = Real.sqrt 5 * w 1 1 := by
    have h := congrFun hw1 1; rw [witnessW_mulVec] at h
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] using h
  have hw2_0 : w 2 0 = 0 := by
    have h := congrFun hw2 0; rw [witnessW_mulVec] at h
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero (by linarith : -Real.sqrt 5 ≠ 0) h.symm
  have hw2_2 : w 2 2 = -Real.sqrt 5 * w 2 1 := by
    have h := congrFun hw2 1; rw [witnessW_mulVec] at h
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] using h
  have hw1_sq : w 1 1 ^ 2 = 1 / 6 := by
    have h1 := hsum_sq 1; rw [hw1_0, hw1_2] at h1; nlinarith [hsq5]
  have hw2_sq : w 2 1 ^ 2 = 1 / 6 := by
    have h2 := hsum_sq 2; rw [hw2_0, hw2_2] at h2; nlinarith [hsq5]
  have hcoord := congrFun heq 1
  simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, one_mul, zero_add] at hcoord
  rw [hw0_1] at hcoord
  nlinarith [hw1_sq, hw2_sq]

/-! ### 3. Complex Conjugate Modal Formula `Eq:8a` (`toda5.tex:236--242`) -/

/-- Real-plus-conjugate-pair modal expansion vector (`Eq:8a`, `toda5.tex:237--238`):
$\bm{\alpha}(t) = c_R e^{\Lambda_R t} \mathbf{w}_R + 2\,\mathrm{Re}[c_I e^{\Lambda_I t}
\mathbf{w}_I]$. -/
noncomputable def complexModalVec (cR ΛR : ℝ) (wR : Fin 3 → ℝ) (cI ΛI : ℂ) (wI : Fin 3 → ℂ)
    (t : ℝ) : Fin 3 → ℝ :=
  fun k ↦ cR * Real.exp (ΛR * t) * wR k + 2 * (cI * Complex.exp (ΛI * t) * wI k).re

theorem complexModalVec_def :
    complexModalVec =
      fun cR ΛR wR cI ΛI wI t k ↦
        cR * Real.exp (ΛR * t) * wR k + 2 * (cI * Complex.exp (ΛI * t) * wI k).re := by rfl

@[simp]
theorem complexModalVec_apply (cR ΛR : ℝ) (wR : Fin 3 → ℝ) (cI ΛI : ℂ) (wI : Fin 3 → ℂ)
    (t : ℝ) (k : Fin 3) :
    complexModalVec cR ΛR wR cI ΛI wI t k =
      cR * Real.exp (ΛR * t) * wR k + 2 * (cI * Complex.exp (ΛI * t) * wI k).re := by rfl

/-- Explicit real trigonometric form of the complex conjugate pair contribution
$2\,\mathrm{Re}[c_I e^{\Lambda_I t} z]$ (`Eq:8a`, `toda5.tex:239--240`). -/
theorem two_mul_re_cexp_eq_trig (cI ΛI z : ℂ) (t : ℝ) :
    2 * (cI * Complex.exp (ΛI * t) * z).re =
      2 * Real.exp (ΛI.re * t) *
        (Real.cos (ΛI.im * t) * (cI * z).re - Real.sin (ΛI.im * t) * (cI * z).im) := by
  have hprod : cI * Complex.exp (ΛI * t) * z = Complex.exp (ΛI * (t : ℂ)) * (cI * z) := by ring
  have hexp : Complex.exp (ΛI * (t : ℂ)) = (Real.exp (ΛI.re * t) : ℂ) *
      ((Real.cos (ΛI.im * t) : ℂ) + (Real.sin (ΛI.im * t) : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_im, zero_add, Complex.ofReal_exp, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hprod, hexp]
  simp only [mul_assoc, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_mul, zero_add]

/-- Trigonometric form of `complexModalVec` (`Eq:8a`, `toda5.tex:239--240`). -/
theorem complexModalVec_eq_real_trig (cR ΛR : ℝ) (wR : Fin 3 → ℝ) (cI ΛI : ℂ)
    (wI : Fin 3 → ℂ) (t : ℝ) (k : Fin 3) :
    complexModalVec cR ΛR wR cI ΛI wI t k =
      cR * Real.exp (ΛR * t) * wR k +
        2 * Real.exp (ΛI.re * t) *
          (Real.cos (ΛI.im * t) * (cI * wI k).re - Real.sin (ΛI.im * t) * (cI * wI k).im) := by
  rw [complexModalVec_apply, two_mul_re_cexp_eq_trig]

/-- When `W *ᵥ wR = ΛR • wR` and `(W.map (algebraMap ℝ ℂ)) *ᵥ wI = ΛI • wI`,
`complexModalVec cR ΛR wR cI ΛI wI` is an exact solution of $\dot{\bm{\alpha}}(t) =
\hat{\mathbf{W}} \bm{\alpha}(t)$ (`Eq:5.2a`, `Eq:8a`). -/
theorem hasDerivAt_complexModalVec {W : Matrix (Fin 3) (Fin 3) ℝ} {cR ΛR : ℝ}
    {wR : Fin 3 → ℝ} {cI ΛI : ℂ} {wI : Fin 3 → ℂ}
    (hwR : W *ᵥ wR = ΛR • wR) (hwI : W.map (algebraMap ℝ ℂ) *ᵥ wI = ΛI • wI) (t : ℝ) :
    HasDerivAt (complexModalVec cR ΛR wR cI ΛI wI)
      (W *ᵥ complexModalVec cR ΛR wR cI ΛI wI t) t := by
  rw [hasDerivAt_pi]
  intro k
  let a : ℝ := ΛI.re; let b : ℝ := ΛI.im; let u : ℝ := (cI * wI k).re; let v : ℝ := (cI * wI k).im
  have hfun : (fun s ↦ complexModalVec cR ΛR wR cI ΛI wI s k) = fun s ↦
      cR * Real.exp (ΛR * s) * wR k +
        2 * Real.exp (a * s) * (Real.cos (b * s) * u - Real.sin (b * s) * v) :=
    funext fun s ↦ complexModalVec_eq_real_trig cR ΛR wR cI ΛI wI s k
  have hd_real : HasDerivAt (fun s ↦ cR * Real.exp (ΛR * s) * wR k)
      (cR * (Real.exp (ΛR * t) * ΛR) * wR k) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ΛR * s) ΛR t := by
      simpa using (hasDerivAt_id t).const_mul ΛR
    simpa only [mul_assoc] using (hlin.exp.const_mul cR).mul_const (wR k)
  have hd_expa : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    exact hlin.exp
  have hd_trig : HasDerivAt (fun s : ℝ ↦ Real.cos (b * s) * u - Real.sin (b * s) * v)
      (-Real.sin (b * t) * b * u - Real.cos (b * t) * b * v) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
    exact (hlin.cos.mul_const u).sub (hlin.sin.mul_const v)
  have hcomb := hd_real.fun_add ((hd_expa.const_mul 2).fun_mul hd_trig)
  rw [← hfun] at hcomb
  refine hcomb.congr_deriv ?_
  have hwR_k : ΛR * wR k = ∑ j : Fin 3, W k j * wR j := by
    simpa [Matrix.mulVec, dotProduct] using (congrFun hwR k).symm
  have hwI_k : ΛI * wI k = ∑ j : Fin 3, (W k j : ℂ) * wI j := by
    simpa [Matrix.mulVec, dotProduct] using (congrFun hwI k).symm
  have hre_deriv : 2 * (cI * Complex.exp (ΛI * t) * (ΛI * wI k)).re =
      (2 * (Real.exp (a * t) * a)) * (Real.cos (b * t) * u - Real.sin (b * t) * v) +
        (2 * Real.exp (a * t)) * (-Real.sin (b * t) * b * u - Real.cos (b * t) * b * v) := by
    have hcI_re : (cI * (ΛI * wI k)).re = a * u - b * v := by
      rw [show cI * (ΛI * wI k) = ΛI * (cI * wI k) by ring, Complex.mul_re]
    have hcI_im : (cI * (ΛI * wI k)).im = a * v + b * u := by
      rw [show cI * (ΛI * wI k) = ΛI * (cI * wI k) by ring, Complex.mul_im]
    rw [two_mul_re_cexp_eq_trig cI ΛI (ΛI * wI k) t, hcI_re, hcI_im]; dsimp [a, b]; ring
  have hsum_re : 2 * (cI * Complex.exp (ΛI * t) * (ΛI * wI k)).re =
      ∑ j : Fin 3, W k j * (2 * (cI * Complex.exp (ΛI * t) * wI j).re) := by
    rw [hwI_k, Finset.mul_sum]; simp only [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show cI * Complex.exp (ΛI * t) * ((W k j : ℂ) * wI j) =
      (W k j : ℂ) * (cI * Complex.exp (ΛI * t) * wI j) by ring, Complex.re_ofReal_mul]; ring
  calc
    cR * (Real.exp (ΛR * t) * ΛR) * wR k +
        ((2 * (Real.exp (a * t) * a)) * (Real.cos (b * t) * u - Real.sin (b * t) * v) +
          (2 * Real.exp (a * t)) * (-Real.sin (b * t) * b * u - Real.cos (b * t) * b * v))
      = cR * Real.exp (ΛR * t) * (ΛR * wR k) +
          2 * (cI * Complex.exp (ΛI * t) * (ΛI * wI k)).re := by rw [← hre_deriv]; ring
    _ = ∑ j : Fin 3, W k j * (cR * Real.exp (ΛR * t) * wR j) +
          ∑ j : Fin 3, W k j * (2 * (cI * Complex.exp (ΛI * t) * wI j).re) := by
      rw [hwR_k, Finset.mul_sum, hsum_re]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (W *ᵥ complexModalVec cR ΛR wR cI ΛI wI t) k := by
      rw [← Finset.sum_add_distrib]
      simp only [Matrix.mulVec, dotProduct, complexModalVec_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 4. Parallel/Transverse Dilatation (`eq:d1`--`eq:d3`) & Amended TBD Criterion -/

/-- Dominant phase-space displacement vector (`eq:d2`, `toda5.tex:257`) associated to the
real eigenvalue $\Lambda_R$ and eigenvector $\mathbf{w}_R$:
$\mathbf{D}_{\mathrm{dom}}(t) = (\bm{\alpha}_0 \cdot \mathbf{w}_R) e^{\Lambda_R t}
\sum_{i=0}^{2} (\mathbf{w}_R)_i \mathbf{e}_{i+1}$. -/
noncomputable def dominantMode2D (vx vy px py : ℝ) (α₀ wR : Fin 3 → ℝ) (ΛR t : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  ((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t)) • ∑ i : Fin 3, wR i • frame2D vx vy px py i.succ

theorem dominantMode2D_def (vx vy px py : ℝ) (α₀ wR : Fin 3 → ℝ) (ΛR t : ℝ) :
    dominantMode2D vx vy px py α₀ wR ΛR t =
      ((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t)) • ∑ i : Fin 3, wR i • frame2D vx vy px py i.succ := by rfl

@[simp]
theorem dominantMode2D_apply (vx vy px py : ℝ) (α₀ wR : Fin 3 → ℝ) (ΛR t : ℝ) :
    dominantMode2D vx vy px py α₀ wR ΛR t =
      ((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t)) • ∑ i : Fin 3, wR i • frame2D vx vy px py i.succ := by rfl

private lemma inner_dominantMode2D_frame2D {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) (α₀ wR : Fin 3 → ℝ) (ΛR t : ℝ) (j : Fin 3) :
    ⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py j.succ⟫_ℝ =
      (α₀ ⬝ᵥ wR) * Real.exp (ΛR * t) * wR j := by
  have hon := orthonormal_iff_ite.mp (frame2D_orthonormal hQ)
  rw [dominantMode2D_apply, inner_smul_left, conj_trivial, sum_inner]
  simp only [inner_smul_left, conj_trivial]
  rw [Finset.sum_eq_single j]
  · rw [hon j.succ j.succ]; simp
  · intro i _ hij
    rw [hon i.succ j.succ, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.succ_inj.mp h) hij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Parallel dilatation $D_\parallel(t) = \langle \mathbf{D}_{\mathrm{dom}}(t), \mathbf{e}_1
\rangle = (\bm{\alpha}_0 \cdot \mathbf{w}_R) e^{\Lambda_R t} (\mathbf{w}_R)_0$
(`toda5.tex:262`). -/
theorem dominantMode2D_parallel {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) (α₀ wR : Fin 3 → ℝ) (ΛR t : ℝ) :
    ⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py 1⟫_ℝ =
      (α₀ ⬝ᵥ wR) * Real.exp (ΛR * t) * wR 0 :=
  inner_dominantMode2D_frame2D hQ α₀ wR ΛR t 0

/-- Transverse dilatation $D_\perp(t) = \sqrt{\langle \mathbf{D}_{\mathrm{dom}}(t),
\mathbf{e}_2 \rangle^2 + \langle \mathbf{D}_{\mathrm{dom}}(t), \mathbf{e}_3 \rangle^2} =
|\bm{\alpha}_0 \cdot \mathbf{w}_R| e^{\Lambda_R t} \sqrt{1 - (\mathbf{w}_R)_0^2}$ for unit
$\mathbf{w}_R$ (`eq:d3`, `toda5.tex:266--269`). -/
theorem dominantMode2D_perp {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) (α₀ wR : Fin 3 → ℝ) (ΛR t : ℝ)
    (hwR : ∑ i : Fin 3, wR i ^ 2 = 1) :
    Real.sqrt (⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py 2⟫_ℝ ^ 2 +
        ⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py 3⟫_ℝ ^ 2) =
      |α₀ ⬝ᵥ wR| * Real.exp (ΛR * t) * Real.sqrt (1 - wR 0 ^ 2) := by
  have h2 := inner_dominantMode2D_frame2D hQ α₀ wR ΛR t 1
  have h3 := inner_dominantMode2D_frame2D hQ α₀ wR ΛR t 2
  change ⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py 2⟫_ℝ = _ at h2
  change ⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py 3⟫_ℝ = _ at h3
  rw [h2, h3]
  have hperp_sq : wR 1 ^ 2 + wR 2 ^ 2 = 1 - wR 0 ^ 2 := by rw [Fin.sum_univ_three] at hwR; linarith
  have hfac : ((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t) * wR 1) ^ 2 +
      ((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t) * wR 2) ^ 2 =
        ((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t)) ^ 2 * (1 - wR 0 ^ 2) := by rw [← hperp_sq]; ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma exp_sub_tendsto_zero {r ΛR : ℝ} (hr : r < ΛR) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp ((r - ΛR) * t)) Filter.atTop (𝓝 (0 : ℝ)) := by
  have harg : Filter.Tendsto (fun t : ℝ ↦ -((ΛR - r) * t)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop (sub_pos.mpr hr))
  have heq : (fun t : ℝ ↦ Real.exp ((r - ΛR) * t)) = fun t : ℝ ↦ Real.exp (-((ΛR - r) * t)) := by
    ext t; ring_nf
  rw [heq]
  exact Real.tendsto_exp_atBot.comp harg

/-- Asymptotic dominance for `complexModalVec` (`eq:d1`, `toda5.tex:250`): when
`ΛI.re < ΛR`, the scaled residual $e^{-\Lambda_R t}(\bm{\alpha}(t) - c_R e^{\Lambda_R t}
\mathbf{w}_R)$ decays to `0` as $t \to \infty$. -/
theorem tendsto_dominant_asymptotic (cR ΛR : ℝ) (wR : Fin 3 → ℝ) (cI ΛI : ℂ)
    (wI : Fin 3 → ℂ) (hdom : ΛI.re < ΛR) :
    Filter.Tendsto
      (fun t ↦ ‖Real.exp (-ΛR * t) •
        (complexModalVec cR ΛR wR cI ΛI wI t - (cR * Real.exp (ΛR * t)) • wR)‖)
      Filter.atTop (𝓝 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero, tendsto_pi_nhds]
  intro k
  have hcoord :
      (fun t ↦ (Real.exp (-ΛR * t) •
          (complexModalVec cR ΛR wR cI ΛI wI t - (cR * Real.exp (ΛR * t)) • wR)) k) =
        fun t ↦ Real.exp (-ΛR * t) * (2 * (cI * Complex.exp (ΛI * t) * wI k).re) := by
    ext t; simp [complexModalVec_apply]
  rw [hcoord]
  let M : ℝ := 2 * ‖cI‖ * ‖wI k‖
  have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ M * Real.exp ((ΛI.re - ΛR) * t))
      Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (exp_sub_tendsto_zero hdom)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun t ↦ ?_)
  have hre_le : |(cI * Complex.exp (ΛI * t) * wI k).re| ≤
      ‖cI‖ * Real.exp (ΛI.re * t) * ‖wI k‖ := by
    calc
      |(cI * Complex.exp (ΛI * t) * wI k).re| ≤ ‖cI * Complex.exp (ΛI * t) * wI k‖ :=
        Complex.abs_re_le_norm _
      _ = ‖cI‖ * ‖Complex.exp (ΛI * (t : ℂ))‖ * ‖wI k‖ := by
        rw [Complex.norm_mul, Complex.norm_mul]
      _ = ‖cI‖ * Real.exp (ΛI.re * t) * ‖wI k‖ := by rw [Complex.norm_exp]; simp
  calc
    ‖Real.exp (-ΛR * t) * (2 * (cI * Complex.exp (ΛI * t) * wI k).re)‖
      = Real.exp (-ΛR * t) * (2 * |(cI * Complex.exp (ΛI * t) * wI k).re|) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos two_pos]
    _ ≤ Real.exp (-ΛR * t) * (2 * (‖cI‖ * Real.exp (ΛI.re * t) * ‖wI k‖)) := by gcongr
    _ = 2 * ‖cI‖ * ‖wI k‖ * (Real.exp (-ΛR * t) * Real.exp (ΛI.re * t)) := by ring
    _ = M * Real.exp ((ΛI.re - ΛR) * t) := by
        dsimp [M]; rw [← Real.exp_add, show -ΛR * t + ΛI.re * t = (ΛI.re - ΛR) * t by ring]

/-- Asymptotic dominance for the real 3-mode expansion `modalExpansion2D` when the remaining
two real eigenvalues satisfy `μ 1 < ΛR` and `μ 2 < ΛR`. -/
theorem tendsto_dominant_asymptotic_real (χ μ : Fin 3 → ℝ) (w : Fin 3 → (Fin 3 → ℝ))
    {ΛR : ℝ} (h0 : μ 0 = ΛR) (h1 : μ 1 < ΛR) (h2 : μ 2 < ΛR) :
    Filter.Tendsto
      (fun t ↦ ‖Real.exp (-ΛR * t) •
        (modalExpansion2D χ μ w t - (χ 0 * Real.exp (ΛR * t)) • w 0)‖)
      Filter.atTop (𝓝 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero, tendsto_pi_nhds]
  intro k
  have hcoord :
      (fun t ↦ (Real.exp (-ΛR * t) •
          (modalExpansion2D χ μ w t - (χ 0 * Real.exp (ΛR * t)) • w 0)) k) =
        fun t ↦ χ 1 * w 1 k * Real.exp ((μ 1 - ΛR) * t) +
          χ 2 * w 2 k * Real.exp ((μ 2 - ΛR) * t) := by
    ext t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, modalExpansion2D_apply,
      Fin.sum_univ_three, h0]
    have e1 : Real.exp (-ΛR * t) * Real.exp (μ 1 * t) = Real.exp ((μ 1 - ΛR) * t) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-ΛR * t) * Real.exp (μ 2 * t) = Real.exp ((μ 2 - ΛR) * t) := by
      rw [← Real.exp_add]; ring_nf
    calc
      Real.exp (-ΛR * t) *
          (χ 0 * Real.exp (ΛR * t) * w 0 k + χ 1 * Real.exp (μ 1 * t) * w 1 k +
            χ 2 * Real.exp (μ 2 * t) * w 2 k - χ 0 * Real.exp (ΛR * t) * w 0 k)
        = χ 1 * w 1 k * (Real.exp (-ΛR * t) * Real.exp (μ 1 * t)) +
            χ 2 * w 2 k * (Real.exp (-ΛR * t) * Real.exp (μ 2 * t)) := by ring
      _ = χ 1 * w 1 k * Real.exp ((μ 1 - ΛR) * t) +
            χ 2 * w 2 k * Real.exp ((μ 2 - ΛR) * t) := by rw [e1, e2]
  rw [hcoord]
  have hsum : Filter.Tendsto
      (fun t : ℝ ↦ χ 1 * w 1 k * Real.exp ((μ 1 - ΛR) * t) +
        χ 2 * w 2 k * Real.exp ((μ 2 - ΛR) * t))
      Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul (exp_sub_tendsto_zero h1)).add
        (tendsto_const_nhds.mul (exp_sub_tendsto_zero h2))
  exact hsum

/-- Physical phase-space asymptotic dominance (`eq:d2`): if `α t` approaches
`((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t)) • wR` after scaling by `Real.exp (-ΛR * t)`, then the
associated tangent displacement `∑ i, α t i • frame2D vx vy px py i.succ` approaches
`dominantMode2D vx vy px py α₀ wR ΛR t` in `EuclideanSpace ℝ (Fin 4)` after scaling by
`Real.exp (-ΛR * t)`. -/
theorem tendsto_dominantMode2D_asymptotic (vx vy px py : ℝ) (α : ℝ → (Fin 3 → ℝ))
    (α₀ wR : Fin 3 → ℝ) (ΛR : ℝ)
    (hα : Filter.Tendsto
      (fun t ↦ ‖Real.exp (-ΛR * t) • (α t - ((α₀ ⬝ᵥ wR) * Real.exp (ΛR * t)) • wR)‖)
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ ‖Real.exp (-ΛR * t) •
        ((∑ i : Fin 3, α t i • frame2D vx vy px py i.succ) -
          dominantMode2D vx vy px py α₀ wR ΛR t)‖)
      Filter.atTop (𝓝 0) := by
  have hpi : ∀ i : Fin 3,
      Filter.Tendsto
        (fun t ↦ Real.exp (-ΛR * t) * (α t i - (α₀ ⬝ᵥ wR) * Real.exp (ΛR * t) * wR i))
        Filter.atTop (𝓝 (0 : ℝ)) := fun i ↦ by
    simpa [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      tendsto_pi_nhds.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hα) i
  have hvec :
      (fun t ↦ Real.exp (-ΛR * t) •
          ((∑ i : Fin 3, α t i • frame2D vx vy px py i.succ) -
            dominantMode2D vx vy px py α₀ wR ΛR t)) =
        fun t ↦ ∑ i : Fin 3,
          (Real.exp (-ΛR * t) * (α t i - (α₀ ⬝ᵥ wR) * Real.exp (ΛR * t) * wR i)) •
            frame2D vx vy px py i.succ := by
    funext t
    simp only [dominantMode2D_apply, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  rw [← tendsto_zero_iff_norm_tendsto_zero, hvec]
  simp only [Fin.sum_univ_three]
  simpa only [zero_smul, add_zero] using
    (((hpi 0).smul_const (frame2D vx vy px py (0 : Fin 3).succ)).add
      ((hpi 1).smul_const (frame2D vx vy px py (1 : Fin 3).succ))).add
        ((hpi 2).smul_const (frame2D vx vy px py (2 : Fin 3).succ))

/-- Amended Toda-Brumer-Duff criterion (`toda5.tex:273`): chaotic motion requires both a
positive real growth exponent $\Lambda_R > 0$ and a flow-aligned component $|(\mathbf{w}_R)_0|$
appreciably smaller than unity ($|(\mathbf{w}_R)_0| < \delta$). -/
def amendedTBDCondition (ΛR : ℝ) (wR : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  0 < ΛR ∧ |wR 0| < δ

theorem amendedTBDCondition_def (ΛR : ℝ) (wR : Fin 3 → ℝ) (δ : ℝ) :
    amendedTBDCondition ΛR wR δ = (0 < ΛR ∧ |wR 0| < δ) := by rfl

@[simp]
theorem amendedTBDCondition_iff (ΛR : ℝ) (wR : Fin 3 → ℝ) (δ : ℝ) :
    amendedTBDCondition ΛR wR δ ↔ 0 < ΛR ∧ |wR 0| < δ := by rfl

/-- Collinearity obstruction (`toda5.tex:272`): if the unit eigenvector $\mathbf{w}_R$ is
purely aligned with the Hamiltonian flow ($|(\mathbf{w}_R)_0| = 1$), then the transverse
dilatation $D_\perp(t)$ vanishes identically even when $\Lambda_R > 0$. -/
theorem dominantMode2D_perp_eq_zero_of_abs_zero_eq_one {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) (α₀ wR : Fin 3 → ℝ) (ΛR t : ℝ)
    (hwR : ∑ i : Fin 3, wR i ^ 2 = 1) (hcol : |wR 0| = 1) :
    Real.sqrt (⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py 2⟫_ℝ ^ 2 +
        ⟪dominantMode2D vx vy px py α₀ wR ΛR t, frame2D vx vy px py 3⟫_ℝ ^ 2) = 0 := by
  have hsq : wR 0 ^ 2 = 1 := by rw [← sq_abs, hcol, one_pow]
  rw [dominantMode2D_perp hQ α₀ wR ΛR t hwR, hsq, sub_self, Real.sqrt_zero, mul_zero]

end

end Papers.arxiv_2310_01915
