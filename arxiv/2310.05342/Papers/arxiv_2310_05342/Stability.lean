module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.StructuralStability
public import Papers.arxiv_2310_05342.Multipliers
public import Papers.arxiv_2310_05342.PeriodicSpectral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform Stability of Fully Discretized IMEX-BDF Fourier-Galerkin Schemes

This module formalizes the fully discretized $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin spectral
scheme and its inhomogeneous residue counterpart for canonical linear hyperbolic relaxation
systems, establishes unconditional step-by-step well-posedness and unique trajectory existence in
the trigonometric polynomial space $P_N$, proves the exponential weighted $L^2$ stability of the
first-order scheme, and proves uniform-in-$\varepsilon$ multistep energy stability for orders
$1 \le q \le 4$ under the parabolic-type $\mathrm{CFL}$ condition
$\Delta t \le c_{\mathrm{CFL}} / N^2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_05342.IsImexBdfSpectralSol`,
  `Papers.arxiv_2310_05342.IsImexBdfSpectralResidueSol`,
  `Papers.arxiv_2310_05342.isImexBdfSpectralSol_iff_residue_zero`: fully discretized
  $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme and its inhomogeneous residue form.
* `Papers.arxiv_2310_05342.existsUnique_imexBdfSpectralSol`,
  `Papers.arxiv_2310_05342.imexBdfTrajectory`: unique global-in-step existence of the
  $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin trajectory from $q$ initial profiles in $P_N$.
* `Papers.arxiv_2310_05342.imexBdf_first_order_stability`: uniform-in-$\varepsilon$ weighted
  $L^2$ energy stability of the first-order fully discretized scheme.
* `Papers.arxiv_2310_05342.imexBdf_inhomogeneous_stability`: uniform-in-$\varepsilon$ multistep
  energy stability with spatial-temporal truncation residue for $1 \le q \le 4$.
* `Papers.arxiv_2310_05342.imexBdf_uniform_stability`: uniform-in-$\varepsilon$ $L^2$ stability
  of the homogeneous $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme for $1 \le q \le 4$.

## Source correspondence

* `arXiv:2310.05342v1`, Section `\label{sec:2-constant}`, Subsection `\label{subsec:stability}`
  (`main.tex` lines 413–608): scheme `\label{scheme1}`, first-order energy estimate
  `\label{eq:stablity-imex1}`, and uniform stability `\label{thm:stability-const}` with multistep
  multiplier estimate `\label{eq:combine-estimate}` and norm equivalence `\label{stability-err}`.
* `arXiv:2310.05342v1`, Subsection `\label{subsec:uniform-accuracy}` (`main.tex` lines 897–961):
  inhomogeneous residue energy recurrence `\label{err-sccuracy}` and discrete Grönwall closure.

## Formalization Notes

None.
-/

public section

open Matrix WithLp MeasureTheory intervalIntegral

namespace Papers.arxiv_2310_05342

/-! ### Fully Discretized IMEX-BDF Fourier-Galerkin Scheme and Well-Posedness -/

section SchemeAndWellPosedness

/-- Predicate stating that a sequence of spatial fields $U_N : \mathbb{N} \to \mathbb{R} \to
\mathbb{R}^n$ lies in the trigonometric polynomial space $P_N$ at every time level and satisfies
the $q$-step $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme with time step $\Delta t$ and
relaxation parameter $\varepsilon$. -/
def IsImexBdfSpectralSol (q N : ℕ) (dt ε : ℝ) {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ m : ℕ, IsTrigPoly N (U_N m)) ∧
    ∀ (m : ℕ) (x : ℝ),
      (∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (m + i.1) x) +
          dt • Matrix.toEuclideanLin A
            (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) x) =
        (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (m + q) x)

theorem isImexBdfSpectralSol_def (q N : ℕ) (dt ε : ℝ) {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsImexBdfSpectralSol q N dt ε A Q U_N =
      ((∀ m : ℕ, IsTrigPoly N (U_N m)) ∧
        ∀ (m : ℕ) (x : ℝ),
          (∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (m + i.1) x) +
              dt • Matrix.toEuclideanLin A
                (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) x) =
            (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (m + q) x)) := by rfl

@[simp, grind =]
theorem isImexBdfSpectralSol_iff (q N : ℕ) (dt ε : ℝ) {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsImexBdfSpectralSol q N dt ε A Q U_N ↔
      (∀ m : ℕ, IsTrigPoly N (U_N m)) ∧
        ∀ (m : ℕ) (x : ℝ),
          (∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (m + i.1) x) +
              dt • Matrix.toEuclideanLin A
                (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) x) =
            (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (m + q) x) := by rfl

/-- Predicate stating that a sequence of spatial fields $U_N$ in $P_N$ satisfies the inhomogeneous
$q$-step $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme with spatial-temporal residue $R$. -/
def IsImexBdfSpectralResidueSol (q N : ℕ) (dt ε : ℝ) {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (R U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ m : ℕ, IsTrigPoly N (U_N m)) ∧
    ∀ (m : ℕ) (x : ℝ),
      (∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (m + i.1) x) +
          dt • Matrix.toEuclideanLin A
            (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) x) -
        (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (m + q) x) = R m x

theorem isImexBdfSpectralResidueSol_def (q N : ℕ) (dt ε : ℝ) {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (R U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsImexBdfSpectralResidueSol q N dt ε A Q R U_N =
      ((∀ m : ℕ, IsTrigPoly N (U_N m)) ∧
        ∀ (m : ℕ) (x : ℝ),
          (∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (m + i.1) x) +
              dt • Matrix.toEuclideanLin A
                (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) x) -
            (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (m + q) x) = R m x) := by rfl

@[simp, grind =]
theorem isImexBdfSpectralResidueSol_iff (q N : ℕ) (dt ε : ℝ) {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (R U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsImexBdfSpectralResidueSol q N dt ε A Q R U_N ↔
      (∀ m : ℕ, IsTrigPoly N (U_N m)) ∧
        ∀ (m : ℕ) (x : ℝ),
          (∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (m + i.1) x) +
              dt • Matrix.toEuclideanLin A
                (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) x) -
            (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (m + q) x) = R m x := by rfl

/-- The homogeneous $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme coincides with the residue
scheme with identically zero residue. -/
theorem isImexBdfSpectralSol_iff_residue_zero (q N : ℕ) (dt ε : ℝ) {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsImexBdfSpectralSol q N dt ε A Q U_N ↔
      IsImexBdfSpectralResidueSol q N dt ε A Q 0 U_N := by
  simp only [isImexBdfSpectralSol_iff, isImexBdfSpectralResidueSol_iff,
    Pi.zero_apply, sub_eq_zero]

private lemma toEuclideanLin_mul_apply {d₁ d₂ d₃ : ℕ} (M₁ : Matrix (Fin d₁) (Fin d₂) ℝ)
    (M₂ : Matrix (Fin d₂) (Fin d₃) ℝ) (v : EuclideanSpace ℝ (Fin d₃)) :
    Matrix.toEuclideanLin M₁ (Matrix.toEuclideanLin M₂ v) =
      Matrix.toEuclideanLin (M₁ * M₂) v := by
  change toLp 2 (M₁ *ᵥ (M₂ *ᵥ v.ofLp)) = toLp 2 ((M₁ * M₂) *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) u = u := by simp

private lemma toEuclideanLin_one_sub_smul_apply {d : ℕ} (σ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 - σ • Q) u = u - σ • Matrix.toEuclideanLin Q u := by
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply]

private noncomputable def imexBdfWindow {n q : ℕ} (dt σ : ℝ) (A M_inv : Matrix (Fin n) (Fin n) ℝ)
    (U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)) : ℕ → Fin q → ℝ → EuclideanSpace ℝ (Fin n)
  | 0 => U₀
  | m + 1 => fun i ↦
      if hi : i.1 + 1 < q then imexBdfWindow dt σ A M_inv U₀ m ⟨i.1 + 1, hi⟩
      else fun x ↦ Matrix.toEuclideanLin M_inv
        (-(∑ j : Fin q, imexBdfAlpha q j.castSucc • imexBdfWindow dt σ A M_inv U₀ m j x) -
          dt • Matrix.toEuclideanLin A
            (∑ j : Fin q, imexBdfGamma q j • deriv (imexBdfWindow dt σ A M_inv U₀ m j) x))

private lemma imexBdfWindow_shift {n q : ℕ} (hq1 : 1 ≤ q) (dt σ : ℝ)
    (A M_inv : Matrix (Fin n) (Fin n) ℝ) (U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)) :
    ∀ (d m : ℕ) (hd : d < q),
      imexBdfWindow dt σ A M_inv U₀ m ⟨d, hd⟩ = imexBdfWindow dt σ A M_inv U₀ (m + d) ⟨0, hq1⟩
  | 0, _, _ => by simp
  | d + 1, m, hd1 => by
      have hd : d < q := by omega
      have hstep : imexBdfWindow dt σ A M_inv U₀ (m + 1) ⟨d, hd⟩ =
          imexBdfWindow dt σ A M_inv U₀ m ⟨d + 1, hd1⟩ := by
        dsimp [imexBdfWindow]; rw [dite_eq_left_of_eq_true (eq_true hd1)]
      rw [← hstep, imexBdfWindow_shift hq1 dt σ A M_inv U₀ d (m + 1) hd]; congr 1; omega

private lemma imexBdfWindow_isTrigPoly {n q N : ℕ} (dt σ : ℝ) (A M_inv : Matrix (Fin n) (Fin n) ℝ)
    {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)} (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i)) :
    ∀ (m : ℕ) (i : Fin q), IsTrigPoly N (imexBdfWindow dt σ A M_inv U₀ m i)
  | 0, i => hU₀ i
  | m + 1, i => by
      have ih := imexBdfWindow_isTrigPoly dt σ A M_inv hU₀ m
      dsimp only [imexBdfWindow]; split_ifs with hi
      · exact ih ⟨i.1 + 1, hi⟩
      · exact IsTrigPoly.toEuclideanLin M_inv <|
          (IsTrigPoly.sum Finset.univ fun j _ ↦ (ih j).smul _).neg.sub <|
          (IsTrigPoly.toEuclideanLin A
            (IsTrigPoly.sum Finset.univ fun j _ ↦ (ih j).deriv.smul _)).smul dt

/-- Under the canonical relaxation condition and $1 \le q \le 4$, for any $\Delta t \ge 0$,
$\varepsilon > 0$, and $q$ initial profiles $U_0^0, \dots, U_0^{q-1} \in P_N$, there exists a
unique trajectory $U_N : \mathbb{N} \to \mathbb{R} \to \mathbb{R}^n$ solving the
$\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme with $U_N^i = U_0^i$ for $0 \le i < q$. -/
theorem existsUnique_imexBdfSpectralSol {n r q N : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {dt ε : ℝ} {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hdt : 0 ≤ dt) (hε : 0 < ε)
    (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i)) :
    ∃! U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
      IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat) U_N ∧
        ∀ i : Fin q, U_N i.1 = U₀ i := by
  set Q := lowerRightBlock hr_le S_hat
  set σ := imexBdfBeta q * dt / ε
  have hσ : 0 ≤ σ := div_nonneg (mul_nonneg (imexBdfBeta_pos hq1 hq4).le hdt) hε.le
  set M_inv := (1 - σ • Q)⁻¹
  have hR_inv : (1 - σ • Q) * M_inv = 1 := Matrix.mul_nonsing_inv _ (h.isUnit_det_one_sub_smul hσ)
  have hBij := h.bijective_one_sub_smul hσ
  have hlast : imexBdfAlpha q (Fin.last q) = 1 := imexBdfAlpha_last hq1 hq4
  let U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun m ↦ imexBdfWindow dt σ A M_inv U₀ m ⟨0, hq1⟩
  have hU_win (m : ℕ) (j : Fin q) : U_N (m + j.1) = imexBdfWindow dt σ A M_inv U₀ m j :=
    (imexBdfWindow_shift hq1 dt σ A M_inv U₀ j.1 m j.2).symm
  have hU_step (m : ℕ) (x : ℝ) : U_N (m + q) x = Matrix.toEuclideanLin M_inv
      (-(∑ j : Fin q, imexBdfAlpha q j.castSucc • U_N (m + j.1) x) -
        dt • Matrix.toEuclideanLin A
          (∑ j : Fin q, imexBdfGamma q j • deriv (U_N (m + j.1)) x)) := by
    have h1 : U_N (m + q) = imexBdfWindow dt σ A M_inv U₀ (m + 1) ⟨q - 1, by omega⟩ := by
      dsimp only [U_N]; rw [show m + q = (m + 1) + (q - 1) by omega,
        ← imexBdfWindow_shift hq1 dt σ A M_inv U₀ (q - 1) (m + 1) (by omega)]
    rw [h1]; dsimp [imexBdfWindow]
    rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ ((q - 1) + 1 < q)))]
    simp_rw [← hU_win m]
  have hU_sol_eq (m : ℕ) (x : ℝ) :
      (∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (m + i.1) x) +
        dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) x) =
        σ • Matrix.toEuclideanLin Q (U_N (m + q) x) := by
    have happ := congrArg (Matrix.toEuclideanLin (1 - σ • Q)) (hU_step m x)
    rw [toEuclideanLin_mul_apply, hR_inv, toEuclideanLin_one_apply,
      toEuclideanLin_one_sub_smul_apply, sub_eq_iff_eq_add] at happ
    conv_lhs => rw [Fin.sum_univ_castSucc, Fin.val_last, hlast, one_smul, happ]
    simp only [Fin.val_castSucc]; abel
  have hU_init (i : Fin q) : U_N i.1 = U₀ i := by
    simpa [U_N, imexBdfWindow] using (imexBdfWindow_shift hq1 dt σ A M_inv U₀ i.1 0 i.2).symm
  refine ⟨U_N, ⟨isImexBdfSpectralSol_iff _ _ _ _ _ _ _ |>.mpr
    ⟨fun m ↦ imexBdfWindow_isTrigPoly dt σ A M_inv hU₀ m ⟨0, hq1⟩, hU_sol_eq⟩, hU_init⟩, ?_⟩
  rintro V_N ⟨hV_sol, hV_init⟩; rw [isImexBdfSpectralSol_iff] at hV_sol
  funext k; refine Nat.strong_induction_on k fun k ih ↦ ?_
  by_cases hk : k < q
  · rw [hV_init ⟨k, hk⟩, hU_init ⟨k, hk⟩]
  · set m := k - q
    rw [← show m + q = k by omega]; funext y; apply hBij.1
    have hprev (j : Fin q) : V_N (m + j.1) = U_N (m + j.1) := ih (m + j.1) (by omega)
    have hV_eq := hV_sol.2 m y; have hU_eq := hU_sol_eq m y
    rw [Fin.sum_univ_castSucc, Fin.val_last, hlast, one_smul] at hV_eq hU_eq
    simp only [Fin.val_castSucc] at hV_eq hU_eq; simp_rw [hprev] at hV_eq
    rw [toEuclideanLin_one_sub_smul_apply, toEuclideanLin_one_sub_smul_apply, ← sub_eq_zero]
    have hcomb : (V_N (m + q) y - σ • Matrix.toEuclideanLin Q (V_N (m + q) y)) -
        (U_N (m + q) y - σ • Matrix.toEuclideanLin Q (U_N (m + q) y)) =
        ((∑ i : Fin q, imexBdfAlpha q i.castSucc • U_N (m + i.1) y + V_N (m + q) y) +
          dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) y) -
          σ • Matrix.toEuclideanLin Q (V_N (m + q) y)) -
        ((∑ i : Fin q, imexBdfAlpha q i.castSucc • U_N (m + i.1) y + U_N (m + q) y) +
          dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (m + i.1)) y) -
          σ • Matrix.toEuclideanLin Q (U_N (m + q) y)) := by abel
    rw [hcomb, sub_eq_zero.mpr hV_eq, sub_eq_zero.mpr hU_eq, sub_self]

/-- Canonical global-in-step $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin trajectory generated from
$q$ initial profiles $U_0^0, \dots, U_0^{q-1} \in P_N$. -/
noncomputable def imexBdfTrajectory {n r q N : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {dt ε : ℝ}
    {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hdt : 0 ≤ dt) (hε : 0 < ε) (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i)) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
  (existsUnique_imexBdfSpectralSol h hq1 hq4 hdt hε hU₀).exists.choose

theorem imexBdfTrajectory_def {n r q N : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {dt ε : ℝ}
    {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hdt : 0 ≤ dt) (hε : 0 < ε) (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i)) :
    imexBdfTrajectory h hq1 hq4 hdt hε hU₀ =
      (existsUnique_imexBdfSpectralSol h hq1 hq4 hdt hε hU₀).exists.choose := by rfl

/-- The trajectory `imexBdfTrajectory` solves the $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin
scheme. -/
theorem imexBdfTrajectory_spec {n r q N : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {dt ε : ℝ}
    {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hdt : 0 ≤ dt) (hε : 0 < ε) (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i)) :
    IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat)
      (imexBdfTrajectory h hq1 hq4 hdt hε hU₀) :=
  (existsUnique_imexBdfSpectralSol h hq1 hq4 hdt hε hU₀).exists.choose_spec.1

/-- On the first $q$ levels, `imexBdfTrajectory` agrees with the prescribed initial data $U_0$. -/
@[simp, grind =]
theorem imexBdfTrajectory_init {n r q N : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {dt ε : ℝ}
    {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hdt : 0 ≤ dt) (hε : 0 < ε) (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i)) (i : Fin q) :
    imexBdfTrajectory h hq1 hq4 hdt hε hU₀ i.1 = U₀ i :=
  (existsUnique_imexBdfSpectralSol h hq1 hq4 hdt hε hU₀).exists.choose_spec.2 i

/-- Every time level of `imexBdfTrajectory` belongs to $P_N$. -/
theorem imexBdfTrajectory_isTrigPoly {n r q N : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {dt ε : ℝ}
    {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hdt : 0 ≤ dt) (hε : 0 < ε) (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i)) (m : ℕ) :
    IsTrigPoly N (imexBdfTrajectory h hq1 hq4 hdt hε hU₀ m) :=
  ((isImexBdfSpectralSol_iff _ _ _ _ _ _ _).mp (imexBdfTrajectory_spec h hq1 hq4 hdt hε hU₀)).1 m

/-- Uniqueness characterization of `imexBdfTrajectory`. -/
theorem imexBdfTrajectory_unique {n r q N : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {dt ε : ℝ}
    {U₀ : Fin q → ℝ → EuclideanSpace ℝ (Fin n)} {U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hdt : 0 ≤ dt) (hε : 0 < ε) (hU₀ : ∀ i : Fin q, IsTrigPoly N (U₀ i))
    (hSol : IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat) U_N)
    (hInit : ∀ i : Fin q, U_N i.1 = U₀ i) :
    U_N = imexBdfTrajectory h hq1 hq4 hdt hε hU₀ :=
  (existsUnique_imexBdfSpectralSol h hq1 hq4 hdt hε hU₀).unique ⟨hSol, hInit⟩
    (existsUnique_imexBdfSpectralSol h hq1 hq4 hdt hε hU₀).exists.choose_spec

end SchemeAndWellPosedness

/-! ### Shared Spatial-Energy and Continuity Helpers -/

section EnergyHelpers

private lemma continuous_sum_apply {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_apply {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, g i x) =
      ∑ i ∈ s, ∫ x in (0 : ℝ)..(2 * Real.pi), g i x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hc := continuous_sum_apply s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add ((hg a (by simp)).intervalIntegrable (μ := volume) _ _)
      (hc.intervalIntegrable (μ := volume) _ _), ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma avg_integral_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x ≤ g x) :
    (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), f x) ≤
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x :=
  mul_le_mul_of_nonneg_left (integral_mono_on Real.two_pi_pos.le
    (hf.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _)
    fun x _ ↦ hfg x) (inv_nonneg.mpr Real.two_pi_pos.le)

private lemma continuous_toEuclideanLin_comp {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin d₂)} (hf : Continuous f) :
    Continuous (fun x ↦ Matrix.toEuclideanLin M (f x)) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap.continuous.comp hf

private lemma continuous_weightedInner {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ Matrix.weightedInner H (u x) (v x)) := by
  simp only [Matrix.weightedInner_def]; exact hu.inner (continuous_toEuclideanLin_comp H hv)

private lemma continuous_weightedQuadForm {m d : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) {f : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ weightedQuadForm G H (fun i ↦ f i x)) := by
  simp only [weightedQuadForm_apply]
  exact continuous_sum_apply Finset.univ fun i _ ↦ continuous_sum_apply Finset.univ fun j _ ↦
    (continuous_weightedInner H (hf i) (hf j)).const_smul (G i j)

private lemma periodicWeightedInner_add_right {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {u v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    periodicWeightedInner H u (v₁ + v₂) =
      periodicWeightedInner H u v₁ + periodicWeightedInner H u v₂ := by
  simp only [periodicWeightedInner_eq_periodicL2Inner]
  rw [show (fun x ↦ Matrix.toEuclideanLin H ((v₁ + v₂) x)) =
    (fun x ↦ Matrix.toEuclideanLin H (v₁ x)) + fun x ↦ Matrix.toEuclideanLin H (v₂ x)
    by funext x; simp]
  exact periodicL2Inner_add_right hu (continuous_toEuclideanLin_comp H hv₁)
    (continuous_toEuclideanLin_comp H hv₂)

private lemma periodicWeightedInner_sub_right {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {u v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    periodicWeightedInner H u (v₁ - v₂) =
      periodicWeightedInner H u v₁ - periodicWeightedInner H u v₂ := by
  simp only [periodicWeightedInner_eq_periodicL2Inner]
  rw [show (fun x ↦ Matrix.toEuclideanLin H ((v₁ - v₂) x)) =
    (fun x ↦ Matrix.toEuclideanLin H (v₁ x)) - fun x ↦ Matrix.toEuclideanLin H (v₂ x)
    by funext x; simp]
  exact periodicL2Inner_sub_right hu (continuous_toEuclideanLin_comp H hv₁)
    (continuous_toEuclideanLin_comp H hv₂)

private lemma periodicWeightedInner_smul_right {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    periodicWeightedInner H u (c • v) = c * periodicWeightedInner H u v := by
  simp only [periodicWeightedInner_eq_periodicL2Inner]
  rw [show (fun x ↦ Matrix.toEuclideanLin H ((c • v) x)) =
    c • fun x ↦ Matrix.toEuclideanLin H (v x) by funext x; simp, periodicL2Inner_smul_right]

private lemma isSymm_symmetrizer_mul_conv {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) :
    (blockDiagMatrix hr_le A₀₁ A₀₂ * A).IsSymm := by
  have hA₀_symm : (blockDiagMatrix hr_le A₀₁ A₀₂).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp h.posDef_blockDiag.isHermitian
  rw [Matrix.IsSymm, Matrix.transpose_mul, hA₀_symm.eq,
    ← ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.2.1]

private lemma periodicWeightedInner_toEuclideanLin_right {d : ℕ} (H M : Matrix (Fin d) (Fin d) ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    periodicWeightedInner H u (fun x ↦ Matrix.toEuclideanLin M (v x)) =
      periodicL2Inner u (fun x ↦ Matrix.toEuclideanLin (H * M) (v x)) := by
  rw [periodicWeightedInner_eq_periodicL2Inner]; congr 1; funext x
  exact toEuclideanLin_mul_apply H M (v x)

private lemma weightedInner_blockDiag_lowerRight_eq_neg {n r : ℕ} (hr_le : r ≤ n)
    (A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedInner (blockDiagMatrix hr_le A₀₁ A₀₂) u
        (Matrix.toEuclideanLin (lowerRightBlock hr_le S_hat) v) =
      -Matrix.weightedInner (-(A₀₂ * S_hat)) (stiffPart hr_le u) (stiffPart hr_le v) := by
  rw [Matrix.weightedInner_def, Matrix.weightedInner_def, inner_toEuclideanLin_blockDiagMatrix,
    equilPart_toEuclideanLin_lowerRightBlock, stiffPart_toEuclideanLin_lowerRightBlock,
    map_zero, inner_zero_right, zero_add, toEuclideanLin_mul_apply, map_neg,
    LinearMap.neg_apply, inner_neg_right, neg_neg]

private lemma deriv_fin_linear_comb {d q : ℕ} (γ : Fin q → ℝ)
    {f : Fin q → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin q, Differentiable ℝ (f i)) (x : ℝ) :
    deriv (fun y ↦ ∑ i : Fin q, γ i • f i y) x = ∑ i : Fin q, γ i • deriv (f i) x := by
  rw [show (fun y ↦ ∑ i : Fin q, γ i • f i y) = ∑ i ∈ Finset.univ, γ i • f i by funext y; simp]
  exact (HasDerivAt.sum fun i _ ↦ ((hf i x).hasDerivAt).const_smul (γ i)).deriv

private lemma mul_le_weighted_sq {a b κ : ℝ} (hκ : 0 < κ) :
    a * b ≤ κ * a ^ 2 + b ^ 2 / (4 * κ) := by
  have hnn : 0 ≤ (2 * κ * a - b) ^ 2 / (4 * κ) := div_nonneg (sq_nonneg _) (by positivity)
  have heq : κ * a ^ 2 + b ^ 2 / (4 * κ) - a * b = (2 * κ * a - b) ^ 2 / (4 * κ) := by
    field_simp [hκ.ne']; ring
  linarith

private lemma dt_mul_N_sq_le_cfl {dt c_CFL : ℝ} {N : ℕ} (hN : 0 < N)
    (hCFL : dt ≤ c_CFL / (N : ℝ) ^ 2) : dt * (N : ℝ) ^ 2 ≤ c_CFL :=
  (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hN) 2)).mp hCFL

private lemma dt_le_cfl {dt c_CFL : ℝ} {N : ℕ} (hcfl : 0 < c_CFL) (hN : 0 < N)
    (hCFL : dt ≤ c_CFL / (N : ℝ) ^ 2) : dt ≤ c_CFL := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; nlinarith
  have hprod := dt_mul_N_sq_le_cfl hN hCFL
  rcases le_total dt 0 with hle | hge <;> nlinarith

end EnergyHelpers

/-! ### First-Order IMEX-BDF Scheme Weighted Energy Stability -/

section FirstOrderStability

private lemma weightedInner_sub_decomp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix.weightedInner H u (u - v) = (1 / 2 : ℝ) * Matrix.weightedInner H u u -
      (1 / 2 : ℝ) * Matrix.weightedInner H v v +
      (1 / 2 : ℝ) * Matrix.weightedInner H (u - v) (u - v) := by
  have hsym : Matrix.weightedInner H v u = Matrix.weightedInner H u v := by
    simpa only [star_trivial] using
      Matrix.weightedInner_conj_symm (Matrix.isHermitian_iff_isSymm.mpr hH) v u
  simp only [Matrix.weightedInner_def, map_sub, inner_sub_left, inner_sub_right] at hsym ⊢
  linarith

private lemma periodicWeightedInner_sub_decomp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u) (hv : Continuous v) :
    periodicWeightedInner H u (u - v) =
      (1 / 2 : ℝ) * periodicWeightedNormSq H u - (1 / 2 : ℝ) * periodicWeightedNormSq H v +
        (1 / 2 : ℝ) * periodicWeightedNormSq H (u - v) := by
  simp only [periodicWeightedNormSq_def, periodicWeightedInner_def, Pi.sub_apply]
  have hcu : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Matrix.weightedInner H (u x) (u x))
      volume 0 (2 * Real.pi) :=
    ((continuous_weightedInner H hu hu).const_smul (1 / 2 : ℝ)).intervalIntegrable 0 (2 * Real.pi)
  have hcv : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Matrix.weightedInner H (v x) (v x))
      volume 0 (2 * Real.pi) :=
    ((continuous_weightedInner H hv hv).const_smul (1 / 2 : ℝ)).intervalIntegrable 0 (2 * Real.pi)
  have hcd :
      IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Matrix.weightedInner H (u x - v x) (u x - v x))
        volume 0 (2 * Real.pi) :=
    ((continuous_weightedInner H (hu.sub hv) (hu.sub hv)).const_smul
      (1 / 2 : ℝ)).intervalIntegrable 0 (2 * Real.pi)
  rw [integral_congr fun x _ ↦ weightedInner_sub_decomp hH (u x) (v x),
    integral_add (hcu.sub hcv) hcd, integral_sub hcu hcv, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma conv_cfl_inner_bound {d N : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} {dt c_CFL κ : ℝ}
    (hu : Continuous u) (hv : IsTrigPoly N v) (hdt : 0 < dt) (hN : 0 < N)
    (hCFL : dt ≤ c_CFL / (N : ℝ) ^ 2) (hκ : 0 < κ) :
    |dt * periodicL2Inner u (fun x ↦ Matrix.toEuclideanLin M (deriv v x))| ≤
      κ * periodicL2Norm u ^ 2 +
        ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ^ 2 * c_CFL / (4 * κ) *
          dt * periodicL2Norm v ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ := ⟨_, rfl⟩
  have hL_nn : 0 ≤ L := hL ▸ norm_nonneg _
  rw [← hL, abs_mul, abs_of_pos hdt]
  have hcs := mul_le_mul_of_nonneg_left ((abs_periodicL2Inner_le hu
    (continuous_toEuclideanLin_comp M hv.deriv.continuous)).trans
    (mul_le_mul_of_nonneg_left (hL ▸ periodicL2Norm_toEuclideanLin_le M hv.deriv.continuous)
      (periodicL2Norm_nonneg _))) hdt.le
  have hy := mul_le_weighted_sq (a := periodicL2Norm u)
    (b := L * dt * periodicL2Norm (deriv v)) hκ
  have hb := mul_le_mul_of_nonneg_left (periodicL2Norm_deriv_sq_le_of_isTrigPoly hv)
    (by positivity : 0 ≤ L ^ 2 * dt ^ 2 / (4 * κ))
  have hc := mul_le_mul_of_nonneg_left (dt_mul_N_sq_le_cfl hN hCFL)
    (by positivity : 0 ≤ L ^ 2 * dt / (4 * κ) * periodicL2Norm v ^ 2)
  have hr1 : dt * (periodicL2Norm u * (L * periodicL2Norm (deriv v))) =
      periodicL2Norm u * (L * dt * periodicL2Norm (deriv v)) := by ring
  have hr2 : (L * dt * periodicL2Norm (deriv v)) ^ 2 / (4 * κ) =
      L ^ 2 * dt ^ 2 / (4 * κ) * periodicL2Norm (deriv v) ^ 2 := by ring
  have hr3 : L ^ 2 * dt ^ 2 / (4 * κ) * ((N : ℝ) ^ 2 * periodicL2Norm v ^ 2) =
      (L ^ 2 * dt / (4 * κ) * periodicL2Norm v ^ 2) * (dt * (N : ℝ) ^ 2) := by ring
  have hr4 : (L ^ 2 * dt / (4 * κ) * periodicL2Norm v ^ 2) * c_CFL =
      L ^ 2 * c_CFL / (4 * κ) * dt * periodicL2Norm v ^ 2 := by ring
  linarith only [hcs, hy, hb, hc, hr1, hr2, hr3, hr4]

/-- Uniform-in-$\varepsilon$ exponential weighted $L^2$ stability of the first-order ($q = 1$)
fully discretized $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme under the $\mathrm{CFL}$
condition $\Delta t \le c_{\mathrm{CFL}} / N^2$. -/
theorem imexBdf_first_order_stability {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL : ℝ} (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hcfl : 0 < c_CFL) :
    ∃ C > 0, ∀ (T₀ T ε dt : ℝ) (N : ℕ) (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)),
      0 < ε → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 →
      IsImexBdfSpectralSol 1 N dt ε A (lowerRightBlock hr_le S_hat) U_N →
      ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
        periodicWeightedNormSq (blockDiagMatrix hr_le A₀₁ A₀₂) (U_N m) ≤
          Real.exp (C * (T - T₀)) *
            periodicWeightedNormSq (blockDiagMatrix hr_le A₀₁ A₀₂) (U_N 0) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hr_pos hr_le)
  set A₀ := blockDiagMatrix hr_le A₀₁ A₀₂
  set Q := lowerRightBlock hr_le S_hat
  have hA₀ : A₀.PosDef := h.posDef_blockDiag
  have hA₀_symm : A₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian
  have hSymAA : (A₀ * A).IsSymm := isSymm_symmetrizer_mul_conv h
  have hM : (-(A₀₂ * S_hat)).PosDef := h.posDef_neg_mul
  obtain ⟨κ₀, hκ₀_def⟩ : ∃ x : ℝ, x = hA₀.isHermitian.minEigenvalue / 2 := ⟨_, rfl⟩
  have hκ₀_pos : 0 < κ₀ := hκ₀_def ▸ half_pos hA₀.minEigenvalue_pos
  have hspd_eq : hA₀.isHermitian.minEigenvalue = 2 * κ₀ := by linarith only [hκ₀_def]
  obtain ⟨L, hL_def⟩ :
      ∃ x : ℝ, x = ‖(Matrix.toEuclideanLin (A₀ * A)).toContinuousLinearMap‖ := ⟨_, rfl⟩
  have hL_nn : 0 ≤ L := hL_def ▸ norm_nonneg _
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = (L ^ 2 + 1) * c_CFL / (4 * κ₀ ^ 2) := ⟨_, rfl⟩
  have hC_pos : 0 < C := hC_def ▸ by positivity
  refine ⟨C, hC_pos, fun T₀ T ε dt N U_N hε hdt hN hCFL hSol m hmT ↦ ?_⟩
  rcases (isImexBdfSpectralSol_iff _ _ _ _ _ _ _).mp hSol with ⟨hTrig, hStep⟩
  have hOneStep (k : ℕ) :
      periodicWeightedNormSq A₀ (U_N (k + 1)) ≤
        (1 + C * dt) * periodicWeightedNormSq A₀ (U_N k) := by
    have hk_eq :
        (U_N (k + 1) - U_N k) + dt • (fun x ↦ Matrix.toEuclideanLin A (deriv (U_N k) x)) =
          (dt / ε) • (fun x ↦ Matrix.toEuclideanLin Q (U_N (k + 1) x)) := by
      funext x; have hs := hStep k x
      rw [Fin.sum_univ_two, Fin.sum_univ_one] at hs
      simp only [Fin.val_zero, Fin.isValue, add_zero, imexBdfAlpha_one, imexBdfGamma_one,
        imexBdfBeta_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, one_mul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hs ⊢
      rw [neg_one_smul] at hs; simpa [sub_eq_add_neg, add_comm] using hs
    have hcu1 := (hTrig (k + 1)).continuous
    have hcu0 := (hTrig k).continuous
    have hcdu0 := (hTrig k).deriv.continuous
    have hlhs := congrArg (periodicWeightedInner A₀ (U_N (k + 1))) hk_eq
    rw [periodicWeightedInner_add_right A₀ hcu1 (hcu1.sub hcu0)
      ((continuous_toEuclideanLin_comp A hcdu0).const_smul dt),
      periodicWeightedInner_smul_right, periodicWeightedInner_smul_right,
      periodicWeightedInner_toEuclideanLin_right] at hlhs
    have hRHS_nonpos : (dt / ε) * periodicWeightedInner A₀ (U_N (k + 1))
        (fun x ↦ Matrix.toEuclideanLin Q (U_N (k + 1) x)) ≤ 0 := by
      have hw : periodicWeightedInner A₀ (U_N (k + 1))
          (fun x ↦ Matrix.toEuclideanLin Q (U_N (k + 1) x)) =
          -periodicWeightedNormSq (-(A₀₂ * S_hat))
            (fun x ↦ stiffPart hr_le (U_N (k + 1) x)) := by
        simp only [periodicWeightedNormSq_def, periodicWeightedInner_def]
        rw [integral_congr fun x _ ↦
          weightedInner_blockDiag_lowerRight_eq_neg hr_le A₀₁ A₀₂ S_hat _ _,
          intervalIntegral.integral_neg]; ring
      rw [hw]
      nlinarith [periodicWeightedNormSq_nonneg hM.posSemidef
        (fun x ↦ stiffPart hr_le (U_N (k + 1) x)), div_nonneg hdt.le hε.le]
    have hsub :=
      periodicL2Inner_sub_left hcu1 hcu0 (continuous_toEuclideanLin_comp (A₀ * A) hcdu0)
    have hibp := periodicL2Inner_toEuclideanLin_deriv_eq_zero hSymAA (hTrig k).isPeriodicSmooth
    have hle0 : periodicWeightedInner A₀ (U_N (k + 1)) (U_N (k + 1) - U_N k) +
        dt * periodicL2Inner (U_N (k + 1) - U_N k)
          (fun x ↦ Matrix.toEuclideanLin (A₀ * A) (deriv (U_N k) x)) ≤ 0 := by
      have hsplit : periodicL2Inner (U_N (k + 1))
            (fun x ↦ Matrix.toEuclideanLin (A₀ * A) (deriv (U_N k) x)) =
          periodicL2Inner (U_N (k + 1) - U_N k)
            (fun x ↦ Matrix.toEuclideanLin (A₀ * A) (deriv (U_N k) x)) := by
        linarith only [hsub, hibp]
      rw [← hsplit, hlhs]; exact hRHS_nonpos
    have hDecomp := periodicWeightedInner_sub_decomp hA₀_symm hcu1 hcu0
    have hDiffCoerc : κ₀ * periodicL2Norm (U_N (k + 1) - U_N k) ^ 2 ≤
        (1 / 2 : ℝ) * periodicWeightedNormSq A₀ (U_N (k + 1) - U_N k) := by
      have hmin := minEigenvalue_mul_periodicL2Norm_sq_le hA₀ (hcu1.sub hcu0)
      rw [hspd_eq] at hmin; linarith only [hmin]
    have hConv := conv_cfl_inner_bound (A₀ * A) (hcu1.sub hcu0) (hTrig k) hdt hN hCFL hκ₀_pos
    rw [← hL_def] at hConv
    have hmin0 : 2 * κ₀ * periodicL2Norm (U_N k) ^ 2 ≤ periodicWeightedNormSq A₀ (U_N k) := by
      have h0 := minEigenvalue_mul_periodicL2Norm_sq_le hA₀ hcu0; rwa [hspd_eq] at h0
    have hBern : L ^ 2 * c_CFL / (4 * κ₀) * dt * periodicL2Norm (U_N k) ^ 2 ≤
        (1 / 2 : ℝ) * (C * dt * periodicWeightedNormSq A₀ (U_N k)) := by
      have h2 := mul_le_mul_of_nonneg_left hmin0
        (by positivity : 0 ≤ L ^ 2 * c_CFL / (8 * κ₀ ^ 2) * dt)
      have hE0_nn := periodicWeightedNormSq_nonneg hA₀.posSemidef (U_N k)
      have h3 : L ^ 2 * c_CFL / (4 * κ₀) * dt * periodicL2Norm (U_N k) ^ 2 =
          L ^ 2 * c_CFL / (8 * κ₀ ^ 2) * dt * (2 * κ₀ * periodicL2Norm (U_N k) ^ 2) := by
        field_simp [hκ₀_pos.ne']; ring
      have h4 : (1 / 2 : ℝ) * (C * dt * periodicWeightedNormSq A₀ (U_N k)) =
          L ^ 2 * c_CFL / (8 * κ₀ ^ 2) * dt * periodicWeightedNormSq A₀ (U_N k) +
            c_CFL / (8 * κ₀ ^ 2) * dt * periodicWeightedNormSq A₀ (U_N k) := by
        rw [hC_def]; ring
      have h5 : 0 ≤ c_CFL / (8 * κ₀ ^ 2) * dt * periodicWeightedNormSq A₀ (U_N k) := by positivity
      linarith only [h2, h3, h4, h5]
    have hneg_abs := neg_abs_le (dt * periodicL2Inner (U_N (k + 1) - U_N k)
      (fun x ↦ Matrix.toEuclideanLin (A₀ * A) (deriv (U_N k) x)))
    linarith only [hle0, hDecomp, hneg_abs, hDiffCoerc, hConv, hBern]
  have hIter (k : ℕ) : periodicWeightedNormSq A₀ (U_N k) ≤
      (1 + C * dt) ^ k * periodicWeightedNormSq A₀ (U_N 0) := by
    induction k with
    | zero => simp
    | succ k ih => exact (hOneStep k).trans <|
        (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ', mul_assoc])
  have hExp : (1 + C * dt) ^ m ≤ Real.exp (C * (T - T₀)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C * dt)]) m).trans <|
      (Real.exp_nat_mul (C * dt) m).symm.le.trans <| Real.exp_le_exp.mpr <| by
        have hm_mul := mul_le_mul_of_nonneg_left (by linarith only [hmT] : (m : ℝ) * dt ≤ T - T₀)
          hC_pos.le
        linarith only [hm_mul, show (m : ℝ) * (C * dt) = C * ((m : ℝ) * dt) by ring]
  exact (hIter m).trans
    (mul_le_mul_of_nonneg_right hExp (periodicWeightedNormSq_nonneg hA₀.posSemidef (U_N 0)))

end FirstOrderStability

/-! ### Higher-Order Inhomogeneous Residue Stability and Uniform Stability -/

section HigherOrderStability

private noncomputable def multistepEnergyG {n q : ℕ} (G : Matrix (Fin q) (Fin q) ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
    weightedQuadForm G A₀ (fun i : Fin q ↦ E_N (k + i.1) x)

private noncomputable def multistepEnergyA {n r q : ℕ} (hr_le : r ≤ n)
    (A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
    weightedQuadForm A_mat M (fun i : Fin (q - 1) ↦ stiffPart hr_le (E_N (k + (i.1 + 1)) x))

private noncomputable def multistepTotalEnergy {n r q : ℕ} (hr_le : r ≤ n)
    (G : Matrix (Fin q) (Fin q) ℝ) (A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin r) (Fin r) ℝ) (σ : ℝ)
    (E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  multistepEnergyG G A₀ E_N k + σ * multistepEnergyA hr_le A_mat M E_N k

private lemma const_mul_sum_periodicL2Norm_sq {d m : ℕ} (c : ℝ)
    {f : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} (hf : ∀ i, Continuous (f i)) :
    c * (∑ i : Fin m, periodicL2Norm (f i) ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), c * ∑ i : Fin m, ‖f i x‖ ^ 2 := by
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ c, mul_assoc]
  congr 1
  rw [integral_sum_apply Finset.univ (g := fun i x ↦ ‖f i x‖ ^ 2)
    (fun i _ ↦ (hf i).norm.pow 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [periodicL2Norm_sq, periodicL2Inner_def]; congr 1
  exact integral_congr fun x _ ↦ real_inner_self_eq_norm_sq (f i x)

private lemma multistepEnergyG_bounds {n q : ℕ} {G : Matrix (Fin q) (Fin q) ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {cG₁ cG₂ : ℝ}
    (hG_bd : ∀ u : Fin q → EuclideanSpace ℝ (Fin n),
      cG₁ * (∑ i, ‖u i‖ ^ 2) ≤ weightedQuadForm G A₀ u ∧
        weightedQuadForm G A₀ u ≤ cG₂ * (∑ i, ‖u i‖ ^ 2))
    {E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} (hCont : ∀ m, Continuous (E_N m)) (k : ℕ) :
    cG₁ * (∑ i : Fin q, periodicL2Norm (E_N (k + i.1)) ^ 2) ≤ multistepEnergyG G A₀ E_N k ∧
      multistepEnergyG G A₀ E_N k ≤ cG₂ * (∑ i : Fin q, periodicL2Norm (E_N (k + i.1)) ^ 2) := by
  rw [const_mul_sum_periodicL2Norm_sq cG₁ fun i ↦ hCont (k + i.1),
    const_mul_sum_periodicL2Norm_sq cG₂ fun i ↦ hCont (k + i.1)]
  have hcQ := continuous_weightedQuadForm G A₀ fun i ↦ hCont (k + i.1)
  have hcS := continuous_sum_apply Finset.univ
    fun i : Fin q ↦ fun _ ↦ (hCont (k + i.1)).norm.pow 2
  exact ⟨avg_integral_mono (hcS.const_smul cG₁) hcQ fun x ↦ (hG_bd _).1,
    avg_integral_mono hcQ (hcS.const_smul cG₂) fun x ↦ (hG_bd _).2⟩

private lemma multistepEnergyA_bounds {n r q : ℕ} (hr_le : r ≤ n)
    {A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ} {M : Matrix (Fin r) (Fin r) ℝ} {cA : ℝ}
    (hA_bd : ∀ w : Fin (q - 1) → EuclideanSpace ℝ (Fin r),
      0 ≤ weightedQuadForm A_mat M w ∧ weightedQuadForm A_mat M w ≤ cA * (∑ i, ‖w i‖ ^ 2))
    {E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} (hCont : ∀ m, Continuous (E_N m)) (k : ℕ) :
    0 ≤ multistepEnergyA hr_le A_mat M E_N k ∧
      multistepEnergyA hr_le A_mat M E_N k ≤ cA * ∑ i : Fin (q - 1),
        periodicL2Norm (fun x ↦ stiffPart hr_le (E_N (k + (i.1 + 1)) x)) ^ 2 := by
  have hw (i : Fin (q - 1)) : Continuous (fun x ↦ stiffPart hr_le (E_N (k + (i.1 + 1)) x)) :=
    (stiffPart hr_le).continuous.comp (hCont (k + (i.1 + 1)))
  rw [const_mul_sum_periodicL2Norm_sq cA hw]
  have hcS := continuous_sum_apply Finset.univ fun i : Fin (q - 1) ↦ fun _ ↦ (hw i).norm.pow 2
  exact ⟨mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (integral_nonneg Real.two_pi_pos.le fun _ _ ↦ (hA_bd _).1),
    avg_integral_mono (continuous_weightedQuadForm A_mat M hw) (hcS.const_smul cA)
      fun x ↦ (hA_bd _).2⟩

private lemma fin_pred_sum_shift_le {q : ℕ} {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) :
    (∑ i : Fin (q - 1), g (i.1 + 1)) ≤ ∑ j : Fin q, g j.1 := by
  let emb : Fin (q - 1) ↪ Fin q :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : (∑ j ∈ Finset.univ.map emb, g j.1) = ∑ i : Fin (q - 1), g (i.1 + 1) :=
    Finset.sum_map Finset.univ emb (fun j ↦ g j.1)
  rw [← heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hg _

private lemma periodicL2Norm_linear_comb_sq_le {d m : ℕ} (γ : Fin m → ℝ)
    {f : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} (hf : ∀ i, Continuous (f i)) :
    periodicL2Norm (fun x ↦ ∑ i : Fin m, γ i • f i x) ^ 2 ≤
      (∑ i : Fin m, γ i ^ 2) * ∑ i : Fin m, periodicL2Norm (f i) ^ 2 := by
  have h1 := (periodicL2Norm_sum_le Finset.univ fun i _ ↦ (hf i).const_smul (γ i)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ periodicL2Norm_smul (γ i) (f i))
  have h2 : (∑ i : Fin m, |γ i| * periodicL2Norm (f i)) ^ 2 ≤
      (∑ i : Fin m, γ i ^ 2) * ∑ i : Fin m, periodicL2Norm (f i) ^ 2 := by
    simpa [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |γ i|) (fun i ↦ periodicL2Norm (f i))
  exact (sq_le_sq₀ (periodicL2Norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (periodicL2Norm_nonneg _))
    |>.mpr h1).trans h2

private lemma periodicL2Norm_psi_sq_le {d q : ℕ} (hq1 : 1 ≤ q) (η : Fin (q - 1) → ℝ)
    {E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d)} (hCont : ∀ m, Continuous (E_N m)) (k : ℕ) :
    periodicL2Norm (fun x ↦ E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x) ^ 2 ≤
      2 * (1 + ∑ i : Fin (q - 1), η i ^ 2) *
        ∑ j : Fin q, periodicL2Norm (E_N ((k + 1) + j.1)) ^ 2 := by
  let u_last := E_N (k + q)
  let u_sum : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x
  have hc_sum : Continuous u_sum :=
    continuous_sum_apply Finset.univ fun i _ ↦ (hCont (k + (i.1 + 1))).const_smul (η i)
  have htri : periodicL2Norm (u_last - u_sum) ^ 2 ≤
      2 * periodicL2Norm u_last ^ 2 + 2 * periodicL2Norm u_sum ^ 2 := by
    have hsq := sq_le_sq₀ (periodicL2Norm_nonneg _)
      (add_nonneg (periodicL2Norm_nonneg u_last) (periodicL2Norm_nonneg u_sum))
      |>.mpr (periodicL2Norm_sub_le (hCont (k + q)) hc_sum)
    nlinarith [sq_nonneg (periodicL2Norm u_last - periodicL2Norm u_sum)]
  have hlast_le : periodicL2Norm u_last ^ 2 ≤
      ∑ j : Fin q, periodicL2Norm (E_N ((k + 1) + j.1)) ^ 2 := by
    let j_last : Fin q := ⟨q - 1, by omega⟩
    dsimp only [u_last]; rw [show k + q = (k + 1) + j_last.1 by dsimp [j_last]; omega]
    exact Finset.single_le_sum (f := fun j : Fin q ↦ periodicL2Norm (E_N ((k + 1) + j.1)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j_last)
  have hsum_le : periodicL2Norm u_sum ^ 2 ≤
      (∑ i : Fin (q - 1), η i ^ 2) * ∑ j : Fin q, periodicL2Norm (E_N ((k + 1) + j.1)) ^ 2 := by
    refine (periodicL2Norm_linear_comb_sq_le η fun i ↦ hCont (k + (i.1 + 1))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    let emb : Fin (q - 1) ↪ Fin q :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : (∑ j ∈ Finset.univ.map emb, periodicL2Norm (E_N ((k + 1) + j.1)) ^ 2) =
        ∑ i : Fin (q - 1), periodicL2Norm (E_N (k + (i.1 + 1))) ^ 2 := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (k + 1) + (emb i).1 = k + (i.1 + 1) := by change (k + 1) + i.1 = _; omega
      rw [hidx]
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  change periodicL2Norm (u_last - u_sum) ^ 2 ≤ _; linarith only [htri, hlast_le, hsum_le]

private lemma multistep_multiplier_term1 {n q : ℕ} {G : Matrix (Fin q) (Fin q) ℝ}
    {A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ} {η : Fin (q - 1) → ℝ} {c : Fin q → ℝ}
    {d₁ d₂ : ℝ} (hmul : IsImexBdfMultiplier q G A_mat η c d₁ d₂) {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA₀ : A₀.PosDef) {E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} (hCont : ∀ m, Continuous (E_N m))
    (k : ℕ) :
    periodicWeightedInner A₀
        (fun x ↦ E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x)
        (fun x ↦ ∑ i : Fin (q + 1), imexBdfAlpha q i • E_N (k + i.1) x) =
      multistepEnergyG G A₀ E_N (k + 1) - multistepEnergyG G A₀ E_N k +
        d₁ * periodicWeightedNormSq A₀
          (fun x ↦ E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x -
            d₂ • ∑ i : Fin q, imexBdfGamma q i • E_N (k + i.1) x) := by
  set Ψ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x
  set Φ : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ i : Fin q, imexBdfGamma q i • E_N (k + i.1) x
  set Θ : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ Ψ x - d₂ • Φ x
  have hpt (x : ℝ) :
      Matrix.weightedInner A₀ (Ψ x) (∑ i : Fin (q + 1), imexBdfAlpha q i • E_N (k + i.1) x) =
        weightedQuadForm G A₀ (fun i : Fin q ↦ E_N ((k + 1) + i.1) x) -
          weightedQuadForm G A₀ (fun i : Fin q ↦ E_N (k + i.1) x) +
          d₁ * Matrix.weightedInner A₀ (Θ x) (Θ x) := by
    have hid1 := (imexBdf_vector_multiplier_identities hmul hA₀
      (fun j : Fin (q + 1) ↦ E_N (k + j.1) x)).1
    simp only [Fin.val_last, Fin.val_castSucc] at hid1
    rwa [show (fun i : Fin q ↦ E_N (k + i.succ.1) x) = fun i ↦ E_N ((k + 1) + i.1) x by
      funext i; rw [Fin.val_succ, show k + (i.1 + 1) = (k + 1) + i.1 by omega],
      Matrix.weightedNorm_sq_of_posSemidef hA₀.posSemidef, ← Matrix.weightedInner_def] at hid1
  have hcG1 := (continuous_weightedQuadForm G A₀ fun i ↦ hCont ((k + 1) + i.1)).intervalIntegrable
    (μ := volume) 0 (2 * Real.pi)
  have hcG0 := (continuous_weightedQuadForm G A₀ fun i ↦ hCont (k + i.1)).intervalIntegrable
    (μ := volume) 0 (2 * Real.pi)
  have hcΘ : Continuous Θ := ((hCont (k + q)).sub
    (continuous_sum_apply Finset.univ fun i _ ↦ (hCont (k + (i.1 + 1))).const_smul (η i))).sub
    ((continuous_sum_apply Finset.univ fun i _ ↦
      (hCont (k + i.1)).const_smul (imexBdfGamma q i)).const_smul d₂)
  have hcD : IntervalIntegrable (fun x ↦ d₁ * Matrix.weightedInner A₀ (Θ x) (Θ x))
      volume 0 (2 * Real.pi) :=
    ((continuous_weightedInner A₀ hcΘ hcΘ).const_smul d₁).intervalIntegrable 0 (2 * Real.pi)
  simp only [periodicWeightedInner_def, periodicWeightedNormSq_def, multistepEnergyG]
  rw [integral_congr fun x _ ↦ hpt x, integral_add (hcG1.sub hcG0) hcD,
    integral_sub hcG1 hcG0, intervalIntegral.integral_const_mul]; ring

private lemma multistep_multiplier_term3 {n r q : ℕ} (hr_le : r ≤ n)
    {G : Matrix (Fin q) (Fin q) ℝ} {A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ}
    {η : Fin (q - 1) → ℝ} {c : Fin q → ℝ} {d₁ d₂ : ℝ}
    (hmul : IsImexBdfMultiplier q G A_mat η c d₁ d₂)
    (A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ}
    (hM : (-(A₀₂ * S_hat)).PosDef) {E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)}
    (hCont : ∀ m, Continuous (E_N m)) (k : ℕ) :
    -periodicWeightedInner (blockDiagMatrix hr_le A₀₁ A₀₂)
        (fun x ↦ E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x)
        (fun x ↦ Matrix.toEuclideanLin (lowerRightBlock hr_le S_hat) (E_N (k + q) x)) =
      multistepEnergyA hr_le A_mat (-(A₀₂ * S_hat)) E_N (k + 1) -
        multistepEnergyA hr_le A_mat (-(A₀₂ * S_hat)) E_N k +
        periodicWeightedNormSq (-(A₀₂ * S_hat))
          (fun x ↦ ∑ i : Fin q, c i • stiffPart hr_le (E_N (k + (i.1 + 1)) x)) := by
  set M := -(A₀₂ * S_hat)
  set W : ℕ → ℝ → EuclideanSpace ℝ (Fin r) := fun m x ↦ stiffPart hr_le (E_N m x)
  have hW_cont (m : ℕ) : Continuous (W m) := (stiffPart hr_le).continuous.comp (hCont m)
  have hpt (x : ℝ) :
      -Matrix.weightedInner (blockDiagMatrix hr_le A₀₁ A₀₂)
          (E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x)
          (Matrix.toEuclideanLin (lowerRightBlock hr_le S_hat) (E_N (k + q) x)) =
        weightedQuadForm A_mat M (fun i : Fin (q - 1) ↦ W ((k + 1) + (i.1 + 1)) x) -
          weightedQuadForm A_mat M (fun i : Fin (q - 1) ↦ W (k + (i.1 + 1)) x) +
          Matrix.weightedInner M (∑ i : Fin q, c i • W (k + (i.1 + 1)) x)
            (∑ i : Fin q, c i • W (k + (i.1 + 1)) x) := by
    rw [weightedInner_blockDiag_lowerRight_eq_neg, neg_neg,
      show stiffPart hr_le (E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x) =
        W (k + q) x - ∑ i : Fin (q - 1), η i • W (k + (i.1 + 1)) x by
          simp [W, map_sub, map_sum, map_smul]]
    have hid2 := (imexBdf_vector_multiplier_identities hmul hM
      (fun j : Fin (q + 1) ↦ W (k + j.1) x)).2
    simp only [Fin.val_last, Fin.val_succ] at hid2
    rwa [show (fun i : Fin (q - 1) ↦ W (k + (i.1 + 2)) x) = fun i ↦ W ((k + 1) + (i.1 + 1)) x by
      funext i; rw [show k + (i.1 + 2) = (k + 1) + (i.1 + 1) by omega],
      Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef, ← Matrix.weightedInner_def] at hid2
  have hcA1 := (continuous_weightedQuadForm A_mat M
    fun i ↦ hW_cont ((k + 1) + (i.1 + 1))).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hcA0 := (continuous_weightedQuadForm A_mat M
    fun i ↦ hW_cont (k + (i.1 + 1))).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hcC : Continuous (fun x ↦ ∑ i : Fin q, c i • W (k + (i.1 + 1)) x) :=
    continuous_sum_apply Finset.univ fun i _ ↦ (hW_cont (k + (i.1 + 1))).const_smul (c i)
  have hcD :=
    (continuous_weightedInner M hcC hcC).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  simp only [periodicWeightedInner_def, periodicWeightedNormSq_def, multistepEnergyA]
  rw [← mul_neg, ← intervalIntegral.integral_neg, integral_congr fun x _ ↦ hpt x,
    integral_add (hcA1.sub hcA0) hcD, integral_sub hcA1 hcA0]; ring

private lemma discrete_inhomogeneous_gronwall {E : ℕ → ℝ} {α src dt : ℝ}
    (hE_nn : ∀ k, 0 ≤ E k) (hα : 0 ≤ α) (hsrc : 0 ≤ src) (hdt : 0 ≤ dt) {m_star : ℕ}
    (hstep : ∀ k < m_star, E (k + 1) ≤ (1 + α * dt) * E k + src * dt) :
    E m_star ≤ Real.exp (α * ((m_star : ℝ) * dt)) * (E 0 + ((m_star : ℝ) * dt) * src) := by
  have hbase : 1 ≤ 1 + α * dt := le_add_of_nonneg_right (mul_nonneg hα hdt)
  have hrec (j : ℕ) (hj : j ≤ m_star) :
      E j ≤ (1 + α * dt) ^ j * E 0 + (j : ℝ) * dt * (1 + α * dt) ^ j * src := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_lt : j < m_star := Nat.lt_of_succ_le hj
      calc
        E (j + 1) ≤ (1 + α * dt) * E j + src * dt := hstep j hj_lt
        _ ≤ (1 + α * dt) *
              ((1 + α * dt) ^ j * E 0 + (j : ℝ) * dt * (1 + α * dt) ^ j * src) + src * dt :=
            add_le_add (mul_le_mul_of_nonneg_left (ih hj_lt.le) (by linarith)) le_rfl
        _ = (1 + α * dt) ^ (j + 1) * E 0 +
              (j : ℝ) * dt * (1 + α * dt) ^ (j + 1) * src + 1 * (dt * src) := by
            rw [pow_succ']; ring
        _ ≤ (1 + α * dt) ^ (j + 1) * E 0 + (j : ℝ) * dt * (1 + α * dt) ^ (j + 1) * src +
              (1 + α * dt) ^ (j + 1) * (dt * src) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_right (one_le_pow₀ hbase) (mul_nonneg hdt hsrc))
        _ = (1 + α * dt) ^ (j + 1) * E 0 +
              ((j + 1 : ℕ) : ℝ) * dt * (1 + α * dt) ^ (j + 1) * src := by push_cast; ring
  have hm := (hrec m_star le_rfl).trans_eq (by ring :
    (1 + α * dt) ^ m_star * E 0 + (m_star : ℝ) * dt * (1 + α * dt) ^ m_star * src =
      (1 + α * dt) ^ m_star * (E 0 + ((m_star : ℝ) * dt) * src))
  have hexp : (1 + α * dt) ^ m_star ≤ Real.exp (α * ((m_star : ℝ) * dt)) :=
    (pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (α * dt)]) m_star).trans_eq <|
      (Real.exp_nat_mul (α * dt) m_star).symm.trans (by ring_nf)
  exact hm.trans (mul_le_mul_of_nonneg_right hexp
    (add_nonneg (hE_nn 0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hdt) hsrc)))

private lemma absorb_implicit_energy_step {E1 E0 C₁ θ dt R_src : ℝ}
    (hE0 : 0 ≤ E0) (hC₁ : 0 ≤ C₁) (hθ : 0 ≤ θ) (hdt : 0 ≤ dt) (hR : 0 ≤ R_src)
    (hθdt : θ * dt ≤ 1 / 2) (hraw : E1 - E0 ≤ C₁ * dt * E0 + θ * dt * E1 + R_src) :
    E1 ≤ (1 + (2 * (C₁ + θ) + 1) * dt) * E0 + 2 * R_src := by
  have h1_sub : 0 < 1 - θ * dt := by linarith only [hθdt]
  have h_c1 : 1 + C₁ * dt ≤ (1 - θ * dt) * (1 + (2 * (C₁ + θ) + 1) * dt) := by
    have hdiff : (1 - θ * dt) * (1 + (2 * (C₁ + θ) + 1) * dt) - (1 + C₁ * dt) =
        dt * ((C₁ + θ) * (1 - 2 * (θ * dt)) + (1 - θ * dt)) := by ring
    have hnn : 0 ≤ dt * ((C₁ + θ) * (1 - 2 * (θ * dt)) + (1 - θ * dt)) :=
      mul_nonneg hdt (add_nonneg (mul_nonneg (add_nonneg hC₁ hθ)
        (by linarith only [hθdt])) h1_sub.le)
    linarith only [hdiff, hnn]
  have h_r : R_src ≤ (1 - θ * dt) * (2 * R_src) := by
    have hm := mul_le_mul_of_nonneg_right (by linarith only [hθdt] : (1 / 2 : ℝ) ≤ 1 - θ * dt)
      (mul_nonneg zero_le_two hR)
    linarith only [hm]
  have hmul_e0 := mul_le_mul_of_nonneg_right h_c1 hE0
  exact le_of_mul_le_mul_left (by linarith only [hraw, hmul_e0, h_r] :
    (1 - θ * dt) * E1 ≤ (1 - θ * dt) * ((1 + (2 * (C₁ + θ) + 1) * dt) * E0 + 2 * R_src)) h1_sub

private lemma multistep_residue_one_step {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {G : Matrix (Fin q) (Fin q) ℝ} {A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ}
    {η : Fin (q - 1) → ℝ} {c : Fin q → ℝ} {d₁ d₂ cG₁ c_CFL : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hcfl : 0 < c_CFL) (hmul : IsImexBdfMultiplier q G A_mat η c d₁ d₂) (hcG₁_pos : 0 < cG₁) :
    ∃ α > 0, ∃ C_src ≥ 0,
      ∀ {ε dt B_res : ℝ} {N k : ℕ} {R E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)},
        0 < ε → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 → 0 ≤ B_res → Continuous (R k) →
        IsImexBdfSpectralResidueSol q N dt ε A (lowerRightBlock hr_le S_hat) R E_N →
        periodicL2Norm (R k) ≤ B_res * dt ^ (q + 1) →
        (∀ m : ℕ, (∑ i : Fin q, periodicL2Norm (E_N (m + i.1)) ^ 2) ≤ cG₁⁻¹ *
          multistepTotalEnergy hr_le G A_mat (blockDiagMatrix hr_le A₀₁ A₀₂) (-(A₀₂ * S_hat))
            (imexBdfBeta q * dt / ε) E_N m) →
        (∀ m : ℕ, 0 ≤ multistepTotalEnergy hr_le G A_mat (blockDiagMatrix hr_le A₀₁ A₀₂)
          (-(A₀₂ * S_hat)) (imexBdfBeta q * dt / ε) E_N m) →
        multistepTotalEnergy hr_le G A_mat (blockDiagMatrix hr_le A₀₁ A₀₂) (-(A₀₂ * S_hat))
            (imexBdfBeta q * dt / ε) E_N (k + 1) ≤
          (1 + α * dt) * multistepTotalEnergy hr_le G A_mat (blockDiagMatrix hr_le A₀₁ A₀₂)
              (-(A₀₂ * S_hat)) (imexBdfBeta q * dt / ε) E_N k +
            (C_src * B_res ^ 2 * dt ^ (2 * q)) * dt := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hr_pos hr_le)
  set A₀ := blockDiagMatrix hr_le A₀₁ A₀₂
  set Q := lowerRightBlock hr_le S_hat
  set M := -(A₀₂ * S_hat)
  have hA₀ : A₀.PosDef := h.posDef_blockDiag
  have hM : M.PosDef := h.posDef_neg_mul
  have hSymAA : (A₀ * A).IsSymm := isSymm_symmetrizer_mul_conv h
  have hd₁ : 0 < d₁ := (isImexBdfMultiplier_iff.mp hmul).2.2.1
  have hβ_pos : 0 < imexBdfBeta q := imexBdfBeta_pos hq1 hq4
  obtain ⟨κ₁, hκ₁_def⟩ : ∃ x : ℝ, x = d₁ * hA₀.isHermitian.minEigenvalue / 2 := ⟨_, rfl⟩
  have hκ₁_pos : 0 < κ₁ := hκ₁_def ▸ half_pos (mul_pos hd₁ hA₀.minEigenvalue_pos)
  obtain ⟨L_AA, hL_AA_def⟩ :
      ∃ x : ℝ, x = ‖(Matrix.toEuclideanLin (A₀ * A)).toContinuousLinearMap‖ := ⟨_, rfl⟩
  have hL_AA_nn : 0 ≤ L_AA := hL_AA_def ▸ norm_nonneg _
  obtain ⟨L_A₀, hL_A₀_def⟩ :
      ∃ x : ℝ, x = ‖(Matrix.toEuclideanLin A₀).toContinuousLinearMap‖ := ⟨_, rfl⟩
  have hL_A₀_nn : 0 ≤ L_A₀ := hL_A₀_def ▸ norm_nonneg _
  obtain ⟨S_γ, hS_γ_def⟩ : ∃ x : ℝ, x = ∑ i : Fin q, imexBdfGamma q i ^ 2 := ⟨_, rfl⟩
  have hS_γ_nn : 0 ≤ S_γ := hS_γ_def ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨C₁, hC₁_def⟩ : ∃ x : ℝ, x = L_AA ^ 2 * c_CFL * S_γ / (4 * κ₁ * cG₁) := ⟨_, rfl⟩
  have hC₁_nn : 0 ≤ C₁ := hC₁_def ▸ by positivity
  obtain ⟨C_Ψ, hC_Ψ_def⟩ : ∃ x : ℝ, x = 2 * (1 + ∑ i : Fin (q - 1), η i ^ 2) / cG₁ := ⟨_, rfl⟩
  have hC_Ψ_pos : 0 < C_Ψ := by
    rw [hC_Ψ_def]
    have hsnn : 0 ≤ ∑ i : Fin (q - 1), η i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact div_pos (by linarith only [hsnn]) hcG₁_pos
  obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ, x = 1 / (C_Ψ * c_CFL) := ⟨_, rfl⟩
  have hκ_pos : 0 < κ := hκ_def ▸ div_pos zero_lt_one (mul_pos hC_Ψ_pos hcfl)
  obtain ⟨θ, hθ_def⟩ : ∃ x : ℝ, x = κ * C_Ψ / 2 := ⟨_, rfl⟩
  have hθ_pos : 0 < θ := hθ_def ▸ half_pos (mul_pos hκ_pos hC_Ψ_pos)
  obtain ⟨C₂, hC₂_def⟩ : ∃ x : ℝ, x = L_A₀ ^ 2 / (2 * κ) := ⟨_, rfl⟩
  have hC₂_nn : 0 ≤ C₂ := hC₂_def ▸ by positivity
  refine ⟨2 * (C₁ + θ) + 1, by positivity, 2 * C₂, by positivity,
    fun {ε dt B_res N k R E_N} hε hdt hN hCFL hB hRk_cont hSol hRk hSum_le_E hE_nn ↦ ?_⟩
  rcases (isImexBdfSpectralResidueSol_iff _ _ _ _ _ _ _ _).mp hSol with ⟨hTrig, hStep⟩
  have hCont (m : ℕ) : Continuous (E_N m) := (hTrig m).continuous
  set σ := imexBdfBeta q * dt / ε
  have hσ_nn : 0 ≤ σ := div_nonneg (mul_nonneg hβ_pos.le hdt.le) hε.le
  let E_tot := multistepTotalEnergy hr_le G A_mat A₀ M σ E_N
  let step_α : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∑ i : Fin (q + 1), imexBdfAlpha q i • E_N (k + i.1) x
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ i : Fin q, imexBdfGamma q i • E_N (k + i.1) x
  let Ψ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ E_N (k + q) x - ∑ i : Fin (q - 1), η i • E_N (k + (i.1 + 1)) x
  let Θ : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ Ψ x - d₂ • Φ x
  have hΦ_trig : IsTrigPoly N Φ := IsTrigPoly.sum Finset.univ fun i _ ↦ (hTrig (k + i.1)).smul _
  have hΨ_trig : IsTrigPoly N Ψ :=
    (hTrig (k + q)).sub (IsTrigPoly.sum Finset.univ fun i _ ↦ (hTrig (k + (i.1 + 1))).smul _)
  have hΘ_trig : IsTrigPoly N Θ := hΨ_trig.sub (hΦ_trig.smul d₂)
  have hEqInner : periodicWeightedInner A₀ Ψ step_α +
      dt * periodicWeightedInner A₀ Ψ (fun x ↦ Matrix.toEuclideanLin A (deriv Φ x)) -
      σ * periodicWeightedInner A₀ Ψ (fun x ↦ Matrix.toEuclideanLin Q (E_N (k + q) x)) =
      periodicWeightedInner A₀ Ψ (R k) := by
    have hpt_eq : step_α + dt • (fun x ↦ Matrix.toEuclideanLin A (deriv Φ x)) -
        σ • (fun x ↦ Matrix.toEuclideanLin Q (E_N (k + q) x)) = R k := by
      funext x
      have hd := deriv_fin_linear_comb (imexBdfGamma q)
        (fun i ↦ (hTrig (k + i.1)).isPeriodicSmooth.differentiable) x
      change step_α x + dt • Matrix.toEuclideanLin A (deriv Φ x) -
        σ • Matrix.toEuclideanLin Q (E_N (k + q) x) = R k x
      rw [hd]; exact hStep k x
    have hc1 : Continuous step_α :=
      continuous_sum_apply Finset.univ fun i _ ↦ (hCont (k + i.1)).const_smul (imexBdfAlpha q i)
    have hc2 : Continuous (fun x ↦ Matrix.toEuclideanLin A (deriv Φ x)) :=
      continuous_toEuclideanLin_comp A hΦ_trig.deriv.continuous
    have hc3 : Continuous (fun x ↦ Matrix.toEuclideanLin Q (E_N (k + q) x)) :=
      continuous_toEuclideanLin_comp Q (hCont (k + q))
    have hcgr := congrArg (periodicWeightedInner A₀ Ψ) hpt_eq
    rwa [periodicWeightedInner_sub_right A₀ hΨ_trig.continuous (hc1.add (hc2.const_smul dt))
      (hc3.const_smul _), periodicWeightedInner_add_right A₀ hΨ_trig.continuous hc1
      (hc2.const_smul dt), periodicWeightedInner_smul_right,
      periodicWeightedInner_smul_right] at hcgr
  have hConvBound :
      |dt * periodicWeightedInner A₀ Ψ (fun x ↦ Matrix.toEuclideanLin A (deriv Φ x))| ≤
        κ₁ * periodicL2Norm Θ ^ 2 + C₁ * dt * E_tot k := by
    rw [periodicWeightedInner_toEuclideanLin_right, show Ψ = Θ + d₂ • Φ by funext x; simp [Θ],
      periodicL2Inner_add_left hΘ_trig.continuous (hΦ_trig.continuous.const_smul d₂)
        (continuous_toEuclideanLin_comp (A₀ * A) hΦ_trig.deriv.continuous),
      periodicL2Inner_smul_left,
      periodicL2Inner_toEuclideanLin_deriv_eq_zero hSymAA hΦ_trig.isPeriodicSmooth,
      mul_zero, add_zero]
    have hconv0 := conv_cfl_inner_bound (A₀ * A) hΘ_trig.continuous hΦ_trig hdt hN hCFL hκ₁_pos
    rw [← hL_AA_def] at hconv0
    have hlin : periodicL2Norm Φ ^ 2 ≤ S_γ * ∑ i : Fin q, periodicL2Norm (E_N (k + i.1)) ^ 2 :=
      hS_γ_def ▸ periodicL2Norm_linear_comb_sq_le (imexBdfGamma q) fun i ↦ hCont (k + i.1)
    have hm1 := mul_le_mul_of_nonneg_left hlin
      (by positivity : 0 ≤ L_AA ^ 2 * c_CFL / (4 * κ₁) * dt)
    have hm2 := mul_le_mul_of_nonneg_left (hSum_le_E k)
      (by positivity : 0 ≤ L_AA ^ 2 * c_CFL * S_γ / (4 * κ₁) * dt)
    have heq_c1 : L_AA ^ 2 * c_CFL * S_γ / (4 * κ₁) * dt * (cG₁⁻¹ * E_tot k) =
        C₁ * dt * E_tot k := by rw [hC₁_def]; field_simp [hκ₁_pos.ne', hcG₁_pos.ne']
    have hr_c1 : L_AA ^ 2 * c_CFL / (4 * κ₁) * dt *
          (S_γ * ∑ i : Fin q, periodicL2Norm (E_N (k + i.1)) ^ 2) =
        L_AA ^ 2 * c_CFL * S_γ / (4 * κ₁) * dt *
          ∑ i : Fin q, periodicL2Norm (E_N (k + i.1)) ^ 2 := by ring
    linarith only [hconv0, hm1, hm2, heq_c1, hr_c1]
  have hResBound : |periodicWeightedInner A₀ Ψ (R k)| ≤
      θ * dt * E_tot (k + 1) + C₂ * B_res ^ 2 * dt ^ (2 * q + 1) := by
    rw [periodicWeightedInner_eq_periodicL2Inner]
    have h1 := (abs_periodicL2Inner_le hΨ_trig.continuous
      (continuous_toEuclideanLin_comp A₀ hRk_cont)).trans
      (mul_le_mul_of_nonneg_left (hL_A₀_def ▸ periodicL2Norm_toEuclideanLin_le A₀ hRk_cont)
        (periodicL2Norm_nonneg _))
    have hκdt_half : 0 < κ * dt / 2 := half_pos (mul_pos hκ_pos hdt)
    have hy := mul_le_weighted_sq (a := periodicL2Norm Ψ)
      (b := L_A₀ * periodicL2Norm (R k)) hκdt_half
    have ha_bound : (κ * dt / 2) * periodicL2Norm Ψ ^ 2 ≤ θ * dt * E_tot (k + 1) := by
      have hpsi := periodicL2Norm_psi_sq_le hq1 η hCont k
      have h1_nn : 0 ≤ 2 * (1 + ∑ i : Fin (q - 1), η i ^ 2) := by
        have hsnn : 0 ≤ ∑ i : Fin (q - 1), η i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith only [hsnn]
      have hm := mul_le_mul_of_nonneg_left (hSum_le_E (k + 1)) h1_nn
      have heq : 2 * (1 + ∑ i : Fin (q - 1), η i ^ 2) * (cG₁⁻¹ * E_tot (k + 1)) =
          C_Ψ * E_tot (k + 1) := by rw [hC_Ψ_def]; ring
      have hm2 := mul_le_mul_of_nonneg_left (by linarith only [hpsi, hm, heq] :
        periodicL2Norm Ψ ^ 2 ≤ C_Ψ * E_tot (k + 1)) hκdt_half.le
      have heq2 : (κ * dt / 2) * (C_Ψ * E_tot (k + 1)) = θ * dt * E_tot (k + 1) := by
        rw [hθ_def]; ring
      linarith only [hm2, heq2]
    have hb_bound : (L_A₀ * periodicL2Norm (R k)) ^ 2 / (4 * (κ * dt / 2)) ≤
        C₂ * B_res ^ 2 * dt ^ (2 * q + 1) := by
      have hsq := sq_le_sq₀ (periodicL2Norm_nonneg _) (by positivity) |>.mpr hRk
      have hexp : (B_res * dt ^ (q + 1)) ^ 2 = B_res ^ 2 * dt ^ (2 * q + 1) * dt := by
        rw [mul_pow, ← pow_mul, show (q + 1) * 2 = (2 * q + 1) + 1 by omega, pow_succ]; ring
      have hm := mul_le_mul_of_nonneg_left (by linarith only [hsq, hexp] :
        periodicL2Norm (R k) ^ 2 ≤ B_res ^ 2 * dt ^ (2 * q + 1) * dt)
        (by positivity : 0 ≤ L_A₀ ^ 2 / (2 * (κ * dt)))
      have heq1 : (L_A₀ * periodicL2Norm (R k)) ^ 2 / (4 * (κ * dt / 2)) =
          L_A₀ ^ 2 / (2 * (κ * dt)) * periodicL2Norm (R k) ^ 2 := by
        field_simp [hκ_pos.ne', hdt.ne']; ring
      have heq2 : L_A₀ ^ 2 / (2 * (κ * dt)) * (B_res ^ 2 * dt ^ (2 * q + 1) * dt) =
          C₂ * B_res ^ 2 * dt ^ (2 * q + 1) := by rw [hC₂_def]; field_simp [hκ_pos.ne', hdt.ne']
      linarith only [hm, heq1, heq2]
    linarith only [h1, hy, ha_bound, hb_bound]
  have hT1 : periodicWeightedInner A₀ Ψ step_α =
      multistepEnergyG G A₀ E_N (k + 1) - multistepEnergyG G A₀ E_N k +
        d₁ * periodicWeightedNormSq A₀ Θ := multistep_multiplier_term1 hmul hA₀ hCont k
  have hT3 : -periodicWeightedInner A₀ Ψ (fun x ↦ Matrix.toEuclideanLin Q (E_N (k + q) x)) =
      multistepEnergyA hr_le A_mat M E_N (k + 1) - multistepEnergyA hr_le A_mat M E_N k +
        periodicWeightedNormSq M
          (fun x ↦ ∑ i : Fin q, c i • stiffPart hr_le (E_N (k + (i.1 + 1)) x)) :=
    multistep_multiplier_term3 hr_le hmul A₀₁ hM hCont k
  have hDampM_nn := mul_nonneg hσ_nn (periodicWeightedNormSq_nonneg hM.posSemidef
    (fun x ↦ ∑ i : Fin q, c i • stiffPart hr_le (E_N (k + (i.1 + 1)) x)))
  have hDampΘ : 2 * κ₁ * periodicL2Norm Θ ^ 2 ≤ d₁ * periodicWeightedNormSq A₀ Θ := by
    have hm := mul_le_mul_of_nonneg_left
      (minEigenvalue_mul_periodicL2Norm_sq_le hA₀ hΘ_trig.continuous) hd₁.le
    have hk_eq :
        d₁ * (hA₀.isHermitian.minEigenvalue * periodicL2Norm Θ ^ 2) =
          2 * κ₁ * periodicL2Norm Θ ^ 2 := by
      rw [hκ₁_def]; ring
    linarith only [hm, hk_eq]
  have hRawStep : E_tot (k + 1) - E_tot k ≤
      C₁ * dt * E_tot k + θ * dt * E_tot (k + 1) + C₂ * B_res ^ 2 * dt ^ (2 * q + 1) := by
    have hm := congrArg (σ * ·) hT3
    have hE1_def : E_tot (k + 1) =
        multistepEnergyG G A₀ E_N (k + 1) + σ * multistepEnergyA hr_le A_mat M E_N (k + 1) := rfl
    have hE0_def : E_tot k =
        multistepEnergyG G A₀ E_N k + σ * multistepEnergyA hr_le A_mat M E_N k := rfl
    have hκ₁_sq_nn : 0 ≤ κ₁ * periodicL2Norm Θ ^ 2 := by positivity
    have habs_R := le_abs_self (periodicWeightedInner A₀ Ψ (R k))
    have habs_C := neg_abs_le (dt * periodicWeightedInner A₀ Ψ
      (fun x ↦ Matrix.toEuclideanLin A (deriv Φ x)))
    linarith only [hEqInner, hT1, hm, hE1_def, hE0_def, hDampM_nn, hDampΘ, hκ₁_sq_nn,
      habs_R, habs_C, hConvBound, hResBound]
  have hθdt_le : θ * dt ≤ 1 / 2 := by
    rw [show θ = 1 / (2 * c_CFL) by rw [hθ_def, hκ_def]; field_simp [hC_Ψ_pos.ne', hcfl.ne']]
    exact (mul_le_mul_of_nonneg_left (dt_le_cfl hcfl hN hCFL) (by positivity)).trans_eq
      (by field_simp [hcfl.ne'])
  have hAbsorb := absorb_implicit_energy_step (hE_nn k) hC₁_nn hθ_pos.le hdt.le
    (by positivity : 0 ≤ C₂ * B_res ^ 2 * dt ^ (2 * q + 1)) hθdt_le hRawStep
  rwa [show 2 * (C₂ * B_res ^ 2 * dt ^ (2 * q + 1)) =
    (2 * C₂ * B_res ^ 2 * dt ^ (2 * q)) * dt by rw [pow_succ]; ring] at hAbsorb

/-- Inhomogeneous multistep $L^2$ stability of the $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin
scheme ($1 \le q \le 4$) with spatial-temporal truncation residue $R$ of order
$\mathcal{O}(\Delta t^{q+1})$ under the $\mathrm{CFL}$ condition
$\Delta t \le c_{\mathrm{CFL}} / N^2$. -/
theorem imexBdf_inhomogeneous_stability {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL T₀ T : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : T₀ ≤ T) :
    ∃ C > 0,
      ∀ (ε dt B_res : ℝ) (N : ℕ) (R E_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)),
        0 < ε → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 → 0 ≤ B_res →
        (∀ m : ℕ, Continuous (R m)) →
        IsImexBdfSpectralResidueSol q N dt ε A (lowerRightBlock hr_le S_hat) R E_N →
        (∀ m : ℕ, T₀ + ((m + q : ℕ) : ℝ) * dt ≤ T →
          periodicL2Norm (R m) ≤ B_res * dt ^ (q + 1)) →
        ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
          periodicL2Norm (E_N m) ^ 2 ≤
            C * (B_res ^ 2 * dt ^ (2 * q) +
              ∑ i : Fin q, (periodicL2Norm (E_N i.1) ^ 2 +
                (dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (E_N i.1 x)) ^ 2)) := by
  set A₀ := blockDiagMatrix hr_le A₀₁ A₀₂
  set M := -(A₀₂ * S_hat)
  have hA₀ : A₀.PosDef := h.posDef_blockDiag
  have hM : M.PosDef := h.posDef_neg_mul
  have hβ_pos : 0 < imexBdfBeta q := imexBdfBeta_pos hq1 hq4
  obtain ⟨G, A_mat, η, c, d₁, d₂, hmul⟩ := exists_imexBdf_scalar_multiplier hq1 hq4
  obtain ⟨hG, hA_mat, _, _, _⟩ := isImexBdfMultiplier_iff.mp hmul
  obtain ⟨cG₁, hcG₁_pos, cG₂, hcG₂_pos, hG_bd⟩ := exists_pos_bounds_weightedQuadForm hG hA₀
  obtain ⟨cA, hcA_nn, hA_bd⟩ := weightedQuadForm_nonneg_and_le hA_mat hM
  obtain ⟨α, hα_pos, C_src, hC_src_nn, hOneStepGen⟩ :=
    multistep_residue_one_step h hq1 hq4 hcfl hmul hcG₁_pos
  obtain ⟨C_init, hC_init_def⟩ : ∃ x : ℝ, x = max cG₂ (imexBdfBeta q * cA) := ⟨_, rfl⟩
  have hC_init_nn : 0 ≤ C_init := hC_init_def ▸ le_trans hcG₂_pos.le (le_max_left _ _)
  have hT_src_nn : 0 ≤ (T - T₀) * C_src := mul_nonneg (sub_nonneg.mpr hT) hC_src_nn
  obtain ⟨C_out, hC_out_def⟩ : ∃ x : ℝ, x =
      1 + cG₁⁻¹ * Real.exp (α * (T - T₀)) * (C_init + (T - T₀) * C_src) := ⟨_, rfl⟩
  have h1_le : (1 : ℝ) ≤ C_out := hC_out_def ▸ le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hcG₁_pos.le) (Real.exp_pos _).le)
      (add_nonneg hC_init_nn hT_src_nn))
  refine ⟨C_out, lt_of_lt_of_le zero_lt_one h1_le,
    fun ε dt B_res N R E_N hε hdt hN hCFL hB hR_cont hSol hR_bound m hmT ↦ ?_⟩
  have hCont (k : ℕ) : Continuous (E_N k) :=
    (((isImexBdfSpectralResidueSol_iff _ _ _ _ _ _ _ _).mp hSol).1 k).continuous
  let InitSum := ∑ i : Fin q, (periodicL2Norm (E_N i.1) ^ 2 +
    (dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (E_N i.1 x)) ^ 2)
  have hInitTerm_nn (i : Fin q) :
      0 ≤ periodicL2Norm (E_N i.1) ^ 2 +
        (dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (E_N i.1 x)) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hdt.le hε.le) (sq_nonneg _))
  have hInit_nn : 0 ≤ InitSum := Finset.sum_nonneg fun i _ ↦ hInitTerm_nn i
  have hB_nn : 0 ≤ B_res ^ 2 * dt ^ (2 * q) := by positivity
  by_cases hm_lt : m < q
  · have hm_in : periodicL2Norm (E_N m) ^ 2 ≤ InitSum :=
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hdt.le hε.le) (sq_nonneg _))).trans
        (Finset.single_le_sum (fun i _ ↦ hInitTerm_nn i) (Finset.mem_univ (⟨m, hm_lt⟩ : Fin q)))
    exact (by linarith only [hm_in, hB_nn] :
      periodicL2Norm (E_N m) ^ 2 ≤ 1 * (B_res ^ 2 * dt ^ (2 * q) + InitSum)).trans
      (mul_le_mul_of_nonneg_right h1_le (add_nonneg hB_nn hInit_nn))
  · set σ := imexBdfBeta q * dt / ε
    have hσ_nn : 0 ≤ σ := div_nonneg (mul_nonneg hβ_pos.le hdt.le) hε.le
    let E_tot := multistepTotalEnergy hr_le G A_mat A₀ M σ E_N
    have hG_coerc (k : ℕ) :
        cG₁ * (∑ i : Fin q, periodicL2Norm (E_N (k + i.1)) ^ 2) ≤ E_tot k := by
      have hg1 := (multistepEnergyG_bounds hG_bd hCont k).1
      have ha1 := mul_nonneg hσ_nn (multistepEnergyA_bounds hr_le hA_bd hCont k).1
      have het : E_tot k =
          multistepEnergyG G A₀ E_N k + σ * multistepEnergyA hr_le A_mat M E_N k := rfl
      linarith only [hg1, ha1, het]
    have hE_nn (k : ℕ) : 0 ≤ E_tot k :=
      (mul_nonneg hcG₁_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hG_coerc k)
    have hSum_le_E (k : ℕ) :
        (∑ i : Fin q, periodicL2Norm (E_N (k + i.1)) ^ 2) ≤ cG₁⁻¹ * E_tot k := by
      have hmul := mul_le_mul_of_nonneg_left (hG_coerc k) (inv_nonneg.mpr hcG₁_pos.le)
      rwa [inv_mul_cancel_left₀ hcG₁_pos.ne'] at hmul
    have hE0_le : E_tot 0 ≤ C_init * InitSum := by
      have hG0 := (multistepEnergyG_bounds hG_bd hCont 0).2
      have hA0 := (multistepEnergyA_bounds hr_le hA_bd hCont 0).2
      simp only [zero_add] at hG0 hA0
      have hW_shift := fin_pred_sum_shift_le (q := q) (g := fun k ↦
        periodicL2Norm (fun x ↦ stiffPart hr_le (E_N k x)) ^ 2) (fun _ ↦ sq_nonneg _)
      have hG_part := hG0.trans (mul_le_mul_of_nonneg_right (hC_init_def ▸ le_max_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hA_part : σ * multistepEnergyA hr_le A_mat M E_N 0 ≤
          C_init * ∑ j : Fin q,
            (dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (E_N j.1 x)) ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_left hA0 hσ_nn
        have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_shift hcA_nn) hσ_nn
        have hr : σ * (cA * ∑ j : Fin q,
              periodicL2Norm (fun x ↦ stiffPart hr_le (E_N j.1 x)) ^ 2) =
            (imexBdfBeta q * cA) * ((dt / ε) *
              ∑ j : Fin q, periodicL2Norm (fun x ↦ stiffPart hr_le (E_N j.1 x)) ^ 2) := by
          dsimp [σ]; ring
        have hsum_w_nn : 0 ≤ ∑ j : Fin q,
            periodicL2Norm (fun x ↦ stiffPart hr_le (E_N j.1 x)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 : σ * multistepEnergyA hr_le A_mat M E_N 0 ≤
            (imexBdfBeta q * cA) * ((dt / ε) *
              ∑ j : Fin q, periodicL2Norm (fun x ↦ stiffPart hr_le (E_N j.1 x)) ^ 2) := by
          linarith only [hm1, hm2, hr]
        have h2 := mul_le_mul_of_nonneg_right
          (hC_init_def ▸ le_max_right cG₂ (imexBdfBeta q * cA))
          (mul_nonneg (div_nonneg hdt.le hε.le) hsum_w_nn)
        rw [← Finset.mul_sum]; exact h1.trans h2
      change multistepEnergyG G A₀ E_N 0 + σ * multistepEnergyA hr_le A_mat M E_N 0 ≤ _
      dsimp only [InitSum]; rw [Finset.sum_add_distrib, mul_add]; exact add_le_add hG_part hA_part
    set m_star := m - (q - 1)
    have hm_star_dt : (m_star : ℝ) * dt ≤ T - T₀ := by
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m (q - 1))) hdt.le
      linarith only [hmul, hmT]
    have hGron := discrete_inhomogeneous_gronwall hE_nn hα_pos.le
      (by positivity : 0 ≤ C_src * B_res ^ 2 * dt ^ (2 * q)) hdt.le (m_star := m_star)
      fun k hk ↦ hOneStepGen hε hdt hN hCFL hB (hR_cont k) hSol
        (hR_bound k (by
          have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k + q ≤ m)) hdt.le
          linarith only [hmul, hmT])) hSum_le_E hE_nn
    let j_last : Fin q := ⟨q - 1, by omega⟩
    have hEm_le : periodicL2Norm (E_N m) ^ 2 ≤ cG₁⁻¹ * E_tot m_star := by
      rw [← show m_star + j_last.1 = m by dsimp [j_last]; omega]
      exact (Finset.single_le_sum (f := fun j : Fin q ↦ periodicL2Norm (E_N (m_star + j.1)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j_last)).trans (hSum_le_E m_star)
    have hexp_mono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_star_dt hα_pos.le)
    have hinner_mono : E_tot 0 + ((m_star : ℝ) * dt) * (C_src * B_res ^ 2 * dt ^ (2 * q)) ≤
        (C_init + (T - T₀) * C_src) * (B_res ^ 2 * dt ^ (2 * q) + InitSum) := by
      have h1 := mul_le_mul_of_nonneg_right hm_star_dt
        (by positivity : 0 ≤ C_src * B_res ^ 2 * dt ^ (2 * q))
      have hexp_prod : (C_init + (T - T₀) * C_src) * (B_res ^ 2 * dt ^ (2 * q) + InitSum) =
          C_init * InitSum + (T - T₀) * (C_src * B_res ^ 2 * dt ^ (2 * q)) +
            (C_init * (B_res ^ 2 * dt ^ (2 * q)) + ((T - T₀) * C_src) * InitSum) := by ring
      have hrem_nn := add_nonneg (mul_nonneg hC_init_nn hB_nn) (mul_nonneg hT_src_nn hInit_nn)
      linarith only [hE0_le, h1, hexp_prod, hrem_nn]
    have h1 := hGron.trans (mul_le_mul hexp_mono hinner_mono
      (add_nonneg (hE_nn 0) (by positivity)) (Real.exp_pos _).le)
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcG₁_pos.le)
    have hcoef_le : cG₁⁻¹ * Real.exp (α * (T - T₀)) * (C_init + (T - T₀) * C_src) ≤ C_out := by
      rw [hC_out_def]; linarith only []
    have hr : cG₁⁻¹ * (Real.exp (α * (T - T₀)) *
          ((C_init + (T - T₀) * C_src) * (B_res ^ 2 * dt ^ (2 * q) + InitSum))) =
        (cG₁⁻¹ * Real.exp (α * (T - T₀)) * (C_init + (T - T₀) * C_src)) *
          (B_res ^ 2 * dt ^ (2 * q) + InitSum) := by ring
    have hstep_f : cG₁⁻¹ * E_tot m_star ≤
        (cG₁⁻¹ * Real.exp (α * (T - T₀)) * (C_init + (T - T₀) * C_src)) *
          (B_res ^ 2 * dt ^ (2 * q) + InitSum) := by linarith only [hm, hr]
    exact hEm_le.trans <| hstep_f.trans <|
      mul_le_mul_of_nonneg_right hcoef_le (add_nonneg hB_nn hInit_nn)

/-- Uniform-in-$\varepsilon$ $L^2$ stability of the homogeneous $q$-step
$\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme ($1 \le q \le 4$) under Yong's canonical
relaxation structure and the parabolic-type $\mathrm{CFL}$ condition
$\Delta t \le c_{\mathrm{CFL}} / N^2$. -/
theorem imexBdf_uniform_stability {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL T₀ T : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : T₀ ≤ T) :
    ∃ C > 0,
      ∀ (ε dt : ℝ) (N : ℕ) (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)),
        0 < ε → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 →
        IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat) U_N →
        ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
          periodicL2Norm (U_N m) ^ 2 ≤
            C * ∑ i : Fin q, (periodicL2Norm (U_N i.1) ^ 2 +
              (dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (U_N i.1 x)) ^ 2) := by
  obtain ⟨C, hC_pos, hInhom⟩ := imexBdf_inhomogeneous_stability h hq1 hq4 hcfl hT
  refine ⟨C, hC_pos, fun ε dt N U_N hε hdt hN hCFL hSol m hmT ↦ ?_⟩
  have hRes := (isImexBdfSpectralSol_iff_residue_zero q N dt ε A
    (lowerRightBlock hr_le S_hat) U_N).mp hSol
  simpa using hInhom ε dt 0 N 0 U_N hε hdt hN hCFL le_rfl (fun _ ↦ continuous_const) hRes
    (fun _ _ ↦ by change periodicL2Norm 0 ≤ 0 * dt ^ (q + 1); simp) m hmT

end HigherOrderStability

end Papers.arxiv_2310_05342
