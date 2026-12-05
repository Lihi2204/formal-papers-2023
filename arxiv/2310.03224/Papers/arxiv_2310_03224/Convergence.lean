module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2310_03224.Algorithms

/-!
# Convergence Analysis of Deterministic One-Bit Singular Value Thresholding Algorithms

Formalization of Section IV.B and Appendices C, D, and F of Arian Eamaz, Farhang Yeganegi, and
Mojtaba Soltanalian, *"Matrix Completion from One-Bit Dither Samples"* (`arXiv:2310.03224v1`),
under standard Lean axioms:

- **Theorem 3 (`\label{ST_theo1}`, Appendix C `\label{Stephania_2}`)**:
  the KKT dual fixed-point identity (`obSvtIDual_eq_self_of_kkt`), the monotonicity cross-term
  inequality `⟨y^{(k-1)} - y, A(X) - A(X^{(k)})⟩₂ ≤ -‖X^{(k)} - X‖_F²` (`\label{ghadboland}`,
  `obSvtI_cross_term_le`), the OB-SVT-I dual descent bound
  `‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - (2 δ_k - δ_k² m) ‖X^{(k)} - X‖_F²`
  (`theorem3_obSvtI_convergence`), and the step-size positivity condition `0 < 2 δ_k - δ_k² m`
  for `0 < δ_k < 2 / m` (`two_mul_sub_sq_mul_pos`).
- **Theorem 4 (`\label{ST_theo2}`, Appendix D `\label{Stephania_3}`)**:
  the OB-SVT-II cross-term bound (`\label{ghadboland❤️❤️}`, `obSvtII_cross_term_le`), the
  unconditional residual descent bound
  `‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - δ_k² ‖(t - A(X^{(k)}))⁺‖₂²` (`\label{kvm_17}`,
  `obSvtII_residual_descent`), the constructive polyhedral Hoffman distance bound to the feasible
  set `{W | t ≤ A(W)}` (`hoffman_polyhedral_dist_le`, `obSvtII_polyhedral_descent`), the
  active-violation lower bound `m ‖P_Ω(X^{(k)} - X)‖_F² ≤ ‖(t - A(X^{(k)}))⁺‖₂²`
  (`\label{ghadboland1❤️}`, `hoffman_lower_bound_of_active_violation`), Theorem 4
  (`theorem4_obSvtII_convergence_maskProj`, `theorem4_obSvtII_convergence`), and a `2 × 2`
  SVT-iterate counterexample (`exists_feasible_ne_violating_theorem4`).
- **Lemma 1 (`\label{St_lemma}`, Appendix F `\label{Stephania_5}`)**:
  Frobenius non-expansiveness of the primal SVT step (`\label{Lip2}`,
  `sq_frobeniusNorm_obSvtIPrimal_sub_le_adjoint`), the sharp `m ‖y^{(k-1)} - y‖₂²` bound for the
  transpose adjoint update (`lemma1_obSvtIPrimal_sub_sq_le`), the `(1 / m) ‖y^{(k-1)} - y‖₂²`
  bound for the Moore–Penrose pseudoinverse update (`\label{ST-AR}`,
  `lemma1_pseudoinv_sub_sq_le`), their Bochner expectation counterparts
  (`lemma1_pseudoinv_expectation_le`, `lemma1_obSvtIPrimal_expectation_le`), and a `2 × 2`
  SVT-iterate counterexample for `m = 2` (`exists_obSvtIPrimal_violating_lemma1_inv_m`).
- **Joint `2 × 2` intended-domain non-vacuity (`convergence_twoByTwo_nonvacuity`)**:
  concrete rank-`1` `2 × 2` dithered matrix completion problem with `m = 2`, `τ = 1`, and
  `δ_k = 1 / 2` simultaneously inhabiting Theorems 3 and 4, the polyhedral Hoffman bound, and
  Lemma 1.

## Main declarations

- `Papers.arxiv_2310_03224.obSvtIDual_eq_self_of_kkt`,
  `Papers.arxiv_2310_03224.obSvtI_cross_term_le`,
  `Papers.arxiv_2310_03224.theorem3_obSvtI_convergence`,
  `Papers.arxiv_2310_03224.two_mul_sub_sq_mul_pos`.
- `Papers.arxiv_2310_03224.obSvtII_cross_term_le`,
  `Papers.arxiv_2310_03224.obSvtII_residual_descent`,
  `Papers.arxiv_2310_03224.hoffman_polyhedral_dist_le`,
  `Papers.arxiv_2310_03224.obSvtII_polyhedral_descent`,
  `Papers.arxiv_2310_03224.hoffman_lower_bound_of_active_violation`,
  `Papers.arxiv_2310_03224.theorem4_obSvtII_convergence_maskProj`,
  `Papers.arxiv_2310_03224.theorem4_obSvtII_convergence`,
  `Papers.arxiv_2310_03224.exists_feasible_ne_violating_theorem4`.
- `Papers.arxiv_2310_03224.sq_frobeniusNorm_obSvtIPrimal_sub_le_adjoint`,
  `Papers.arxiv_2310_03224.lemma1_obSvtIPrimal_sub_sq_le`,
  `Papers.arxiv_2310_03224.lemma1_pseudoinv_sub_sq_le`,
  `Papers.arxiv_2310_03224.lemma1_pseudoinv_expectation_le`,
  `Papers.arxiv_2310_03224.lemma1_obSvtIPrimal_expectation_le`,
  `Papers.arxiv_2310_03224.exists_obSvtIPrimal_violating_lemma1_inv_m`.
- `Papers.arxiv_2310_03224.convergence_twoByTwo_nonvacuity`.

## Source correspondence

- `OB-MC-ver02.tex`:
  - Section IV.B (`\label{conv1}`, line 1071).
  - Appendix C.
  - Appendix D.
  - Appendix F.

## Formalization Notes

- Theorem 4 (`\label{ST_theo2}`, Appendix D `\label{Stephania_3}`, equation
  `\eqref{ghadboland1❤️}`): Hoffman's inequality bounds the distance from `X^{(k)}` to the
  feasible polyhedron `{W | t ≤ A(W)}` (`hoffman_polyhedral_dist_le`), not the distance to a
  particular feasible matrix `X`. When `X^{(k)} ≠ X` already satisfies `t ≤ A(X^{(k)})`,
  `(t - A(X^{(k)}))⁺ = 0` so strict step descent fails (`exists_feasible_ne_violating_theorem4`).
  The residual descent `\eqref{kvm_17}` holds unconditionally (`obSvtII_residual_descent`), and
  `\eqref{ghadboland1❤️}` holds on the active branch `A(X^{(k)}) ≤ A(X) ≤ t`
  (`hoffman_lower_bound_of_active_violation`).
- Lemma 1 (`\label{St_lemma}`, Appendix F `\label{Stephania_5}`, line 1718 and equations
  `\eqref{ST-AR2}`–`\eqref{StephanieEamaz}`): line 1718 equates `σ_max²(A*)` with
  `σ_max²(B†) = 1 / m`. Since `A* = Bᵀ` satisfies `Bᵀ B = m Pᵀ P`, `σ_max²(A*) = m`
  (`lemma1_obSvtIPrimal_sub_sq_le`), whereas `B† = (1 / m) Bᵀ` satisfies `σ_max²(B†) = 1 / m`
  (`lemma1_pseudoinv_sub_sq_le`); for `m = 2`, the unscaled adjoint update can exceed the `1 / m`
  bound (`exists_obSvtIPrimal_violating_lemma1_inv_m`).
-/

public section

namespace Papers.arxiv_2310_03224

open MeasureTheory
open scoped Matrix

/-! ### Private Helpers for `2 × 2` Diagonal SVT Calculations -/

section PrivateHelpers

open scoped Matrix.Norms.Frobenius

private lemma sq_frobeniusNorm_diagonal_fin2 (a b : ℝ) :
    ‖Matrix.diagonal ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  simp only [Fin.sum_univ_two, Matrix.diagonal_apply]
  norm_num
  ring

private lemma obSvtIPrimal_eq_diagonal_fin2 {m : ℕ}
    (Ω : Finset (Fin 2 × Fin 2)) (R : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (y : Fin m × Ω → ℝ) {a b : ℝ}
    (hadj : oneBitMCAdjoint Ω R y = Matrix.diagonal ![a, b]) :
    obSvtIPrimal Ω R τ y =
      Matrix.diagonal ![Real.softThreshold τ a, Real.softThreshold τ b] := by
  rw [obSvtIPrimal_def, hadj, Matrix.singularValueThreshold_diagonal _ hτ]
  congr 1
  funext i
  fin_cases i <;> rfl

end PrivateHelpers

/-! ### 1. Theorem 3: Convergence Analysis of OB-SVT-I -/

section Theorem3ObSvtI

variable {I J : Type*} {m : ℕ}

/-- At a KKT primal–dual pair `(X, y)` satisfying dual nonnegativity `0 ≤ y`, primal feasibility
`t ≤ A(X)`, and complementary slackness `∀ p, y p * (t p - A(X) p) = 0`, `y` is a fixed point of
`obSvtIDual` for every nonnegative step size `0 ≤ δ` (`\label{kvm_16}` and Appendix C, line
1424). -/
theorem obSvtIDual_eq_self_of_kkt (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Matrix I J ℝ) (y : Fin m × Ω → ℝ)
    (hy : ∀ p, 0 ≤ y p) (hfeas : t ≤ oneBitMCOp Ω R X)
    (hcomp : ∀ p, y p * (t p - oneBitMCOp Ω R X p) = 0) :
    obSvtIDual Ω R t δ y X = y := by
  ext p
  rw [obSvtIDual_apply]
  rcases mul_eq_zero.mp (hcomp p) with hyp | hslack
  · rw [hyp, zero_add]
    have hle : δ * (t p - oneBitMCOp Ω R X p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδ (sub_nonpos.mpr (hfeas p))
    exact (posPart_eq_zero_iff _).mpr hle
  · rw [hslack, mul_zero, add_zero]
    exact posPart_eq_self_of_nonneg (hy p)

open scoped Matrix.Norms.Frobenius in
/-- Monotonicity cross-term inequality (`\label{ghadboland}` in Appendix C):
for `X^{(k)} = obSvtIPrimal Ω R τ y^{(k-1)}` and `X = obSvtIPrimal Ω R τ y`,
`⟨y^{(k-1)} - y, A(X) - A(X^{(k)})⟩₂ ≤ -‖X^{(k)} - X‖_F²`. -/
theorem obSvtI_cross_term_le [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (τ : ℝ)
    (yk1 y : Fin m × Ω → ℝ) :
    let Xk := obSvtIPrimal Ω R τ yk1
    let X := obSvtIPrimal Ω R τ y
    ∑ p : Fin m × Ω, (yk1 p - y p) * (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p) ≤
      -‖Xk - X‖ ^ 2 := by
  intro Xk X
  have hmono := Matrix.frobenius_inner_sub_singularValueThreshold_nonneg τ
    (oneBitMCAdjoint Ω R yk1) (oneBitMCAdjoint Ω R y)
  rw [← obSvtIPrimal_def Ω R τ yk1, ← obSvtIPrimal_def Ω R τ y] at hmono
  change 0 ≤ Matrix.frobeniusBilin I J
    ((oneBitMCAdjoint Ω R yk1 - Xk) - (oneBitMCAdjoint Ω R y - X)) (Xk - X) at hmono
  have hdecomp :
      (oneBitMCAdjoint Ω R yk1 - Xk) - (oneBitMCAdjoint Ω R y - X) =
        oneBitMCAdjoint Ω R (yk1 - y) - (Xk - X) := by
    rw [oneBitMCAdjoint_sub]
    abel
  rw [hdecomp, (Matrix.frobeniusBilin I J).map_sub, LinearMap.sub_apply,
    Matrix.frobeniusBilin_self_eq_norm_sq, frobeniusBilin_oneBitMCAdjoint_left] at hmono
  have hsum_neg :
      (∑ p : Fin m × Ω, (yk1 p - y p) * (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p)) =
        -∑ p : Fin m × Ω, (yk1 - y) p * oneBitMCOp Ω R (Xk - X) p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.sub_apply, oneBitMCOp_sub]
    ring
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 3** (`\label{ST_theo1}`, equation `\eqref{MySt_forever}`, Appendix C
`\label{Stephania_2}`): convergence of the OB-SVT-I dual iterates `y^{(k)}`,
`‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - (2 δ_k - δ_k² m) ‖X^{(k)} - X‖_F²`. -/
theorem theorem3_obSvtI_convergence [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × Ω → ℝ) (τ : ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × Ω → ℝ)
    (hfixed : obSvtIDual Ω R t δk y (obSvtIPrimal Ω R τ y) = y) :
    let Xk := obSvtIPrimal Ω R τ yk1
    let X := obSvtIPrimal Ω R τ y
    let yk := obSvtIDual Ω R t δk yk1 Xk
    ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤
      (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) - (2 * δk - δk ^ 2 * (m : ℝ)) * ‖Xk - X‖ ^ 2 := by
  intro Xk X yk
  have hy : y = vecPosPart (y + δk • (t - oneBitMCOp Ω R X)) := by
    rw [← obSvtIDual_def, hfixed]
  have hnonexp :
      (∑ p : Fin m × Ω, (yk p - y p) ^ 2) ≤
        ∑ p : Fin m × Ω,
          ((yk1 p - y p) + δk * (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p)) ^ 2 := by
    have h1 := sum_sq_vecPosPart_sub_le
      (yk1 + δk • (t - oneBitMCOp Ω R Xk))
      (y + δk • (t - oneBitMCOp Ω R X))
    have h2 : yk = vecPosPart (yk1 + δk • (t - oneBitMCOp Ω R Xk)) :=
      obSvtIDual_def Ω R t δk yk1 Xk
    rw [← h2, ← hy] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hexpand :
      (∑ p : Fin m × Ω,
        ((yk1 p - y p) + δk * (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p)) ^ 2) =
        (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) +
          2 * δk * (∑ p : Fin m × Ω,
            (yk1 p - y p) * (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p)) +
          δk ^ 2 * (∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hcross := obSvtI_cross_term_le Ω R τ yk1 y
  dsimp only [Xk, X] at hcross
  have hcross_scaled :
      2 * δk * (∑ p : Fin m × Ω,
        (yk1 p - y p) * (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p)) ≤
        -2 * δk * ‖Xk - X‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ 2 * δk)
    linarith
  have hop :
      (∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p) ^ 2) ≤
        (m : ℝ) * ‖Xk - X‖ ^ 2 := by
    have hsub :
        (∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p) ^ 2) =
          ∑ p : Fin m × Ω, (oneBitMCOp Ω R (Xk - X) p) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [oneBitMCOp_sub, Pi.sub_apply]
      ring
    rw [hsub]
    exact sum_sq_oneBitMCOp_le Ω R hR (Xk - X)
  have hop_scaled :
      δk ^ 2 * (∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p) ^ 2) ≤
        δk ^ 2 * ((m : ℝ) * ‖Xk - X‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hop (sq_nonneg δk)
  linarith

/-- Step-size positivity condition for Theorem 3 (Section IV.B, line 888):
for `0 < m`, `0 < δk`, and `δk < 2 / m`, `0 < 2 δk - δk² m`. -/
theorem two_mul_sub_sq_mul_pos {m : ℕ} (hm : 0 < m) {δk : ℝ}
    (hδ0 : 0 < δk) (hδ1 : δk < 2 / (m : ℝ)) :
    0 < 2 * δk - δk ^ 2 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : δk * (m : ℝ) < 2 := (lt_div_iff₀ hm_pos).mp hδ1
  have hfac : 2 * δk - δk ^ 2 * (m : ℝ) = δk * (2 - δk * (m : ℝ)) := by ring
  rw [hfac]
  exact mul_pos hδ0 (by linarith)

end Theorem3ObSvtI

/-! ### 2. Theorem 4: Convergence Analysis of OB-SVT-II -/

section Theorem4ObSvtII

variable {I J : Type*} {m : ℕ}

/-- Cross-term inequality for OB-SVT-II (`\label{ghadboland❤️❤️}` in Appendix D):
under `obSvtIIDual Ω R t δk yk1 Xk ≤ y` and `0 ≤ δk`,
`δ_k ⟨y^{(k-1)} - y, (t - A(X^{(k)}))⁺⟩₂ ≤ -δ_k² ‖(t - A(X^{(k)}))⁺‖₂²`. -/
theorem obSvtII_cross_term_le (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ)
    (hle : obSvtIIDual Ω R t δk yk1 Xk ≤ y) :
    δk * (∑ p : Fin m × Ω,
        (yk1 p - y p) * vecPosPart (t - oneBitMCOp Ω R Xk) p) ≤
      -δk ^ 2 * ∑ p : Fin m × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hp := hle p
  rw [obSvtIIDual_apply] at hp
  rw [vecPosPart_apply, Pi.sub_apply]
  have hr_nn : 0 ≤ posPart (t p - oneBitMCOp Ω R Xk p) := posPart_nonneg _
  have hdiff : yk1 p - y p ≤ -δk * posPart (t p - oneBitMCOp Ω R Xk p) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hdiff (mul_nonneg hδk hr_nn)
  linarith

/-- Unconditional residual descent bound for OB-SVT-II (`\label{kvm_17}` in Appendix D):
under `obSvtIIDual Ω R t δk yk1 Xk ≤ y` and `0 ≤ δk`,
`‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - δ_k² ‖(t - A(X^{(k)}))⁺‖₂²`. -/
theorem obSvtII_residual_descent (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ)
    (hle : obSvtIIDual Ω R t δk yk1 Xk ≤ y) :
    let yk := obSvtIIDual Ω R t δk yk1 Xk
    ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤
      (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) -
        δk ^ 2 * ∑ p : Fin m × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2 := by
  intro yk
  have hexpand :
      (∑ p : Fin m × Ω, (yk p - y p) ^ 2) =
        (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) +
          2 * (δk * ∑ p : Fin m × Ω,
            (yk1 p - y p) * vecPosPart (t - oneBitMCOp Ω R Xk) p) +
          δk ^ 2 * ∑ p : Fin m × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [yk]
    rw [obSvtIIDual_apply, vecPosPart_apply, Pi.sub_apply]
    ring
  have hcross := obSvtII_cross_term_le Ω R t hδk yk1 y Xk hle
  linarith

private noncomputable def hoffmanCoordProj {m : ℕ} (r γ : Fin m → ℝ) (xfeas xk : ℝ) : ℝ := by
  classical
  let V : Finset (Fin m) := Finset.univ.filter fun ℓ : Fin m ↦ r ℓ * xk < r ℓ * γ ℓ
  exact if hV : V.Nonempty then
    if xk ≤ xfeas then V.sup' hV γ else V.inf' hV γ
  else xk

private lemma hoffmanCoordProj_spec {m : ℕ} (r γ : Fin m → ℝ)
    (hr : ∀ ℓ : Fin m, (r ℓ) ^ 2 = 1) {xfeas : ℝ}
    (hfeas : ∀ ℓ : Fin m, r ℓ * γ ℓ ≤ r ℓ * xfeas) (xk : ℝ) :
    let w := hoffmanCoordProj r γ xfeas xk
    (∀ ℓ : Fin m, r ℓ * γ ℓ ≤ r ℓ * w) ∧
    (xk - w) ^ 2 ≤ ∑ ℓ : Fin m, (posPart (r ℓ * γ ℓ - r ℓ * xk)) ^ 2 ∧
    ((∀ ℓ₁ ℓ₂ : Fin m, r ℓ₁ = r ℓ₂ ∧ γ ℓ₁ = γ ℓ₂) →
      (m : ℝ) * (xk - w) ^ 2 ≤ ∑ ℓ : Fin m, (posPart (r ℓ * γ ℓ - r ℓ * xk)) ^ 2) := by
  classical
  let V : Finset (Fin m) := Finset.univ.filter fun ℓ : Fin m ↦ r ℓ * xk < r ℓ * γ ℓ
  by_cases hV : V.Nonempty
  · by_cases hle : xk ≤ xfeas
    · have hw : hoffmanCoordProj r γ xfeas xk = V.sup' hV γ := by
        simp [hoffmanCoordProj, V, hV, hle]
      have hV_prop : ∀ ℓ ∈ V, r ℓ = 1 ∧ xk < γ ℓ ∧ γ ℓ ≤ xfeas := fun ℓ hℓ ↦ by
        have hlt : r ℓ * xk < r ℓ * γ ℓ := (Finset.mem_filter.mp hℓ).2
        have hfl := hfeas ℓ
        rcases sq_eq_one_iff.mp (hr ℓ) with hr1 | hrn1
        · exact ⟨hr1, by rw [hr1] at hlt; linarith, by rw [hr1] at hfl; linarith⟩
        · exfalso
          rw [hrn1] at hlt hfl
          linarith
      have hw_le : V.sup' hV γ ≤ xfeas :=
        Finset.sup'_le hV γ fun ℓ hℓ ↦ (hV_prop ℓ hℓ).2.2
      obtain ⟨ℓs, hℓs, hsup_eq⟩ := Finset.exists_mem_eq_sup' hV γ
      have hℓs_prop := hV_prop ℓs hℓs
      have hxk_lt : xk < V.sup' hV γ := by linarith [hℓs_prop.2.1]
      have hsq_eq : (xk - V.sup' hV γ) ^ 2 = (posPart (r ℓs * γ ℓs - r ℓs * xk)) ^ 2 := by
        rw [hℓs_prop.1, one_mul, one_mul, ← hsup_eq,
          posPart_eq_self_of_nonneg (by linarith)]
        ring
      refine ⟨?_, ?_, ?_⟩
      · intro ℓ
        rw [hw]
        by_cases hℓ : ℓ ∈ V
        · rw [(hV_prop ℓ hℓ).1, one_mul, one_mul]
          exact Finset.le_sup' γ hℓ
        · have hge : r ℓ * γ ℓ ≤ r ℓ * xk :=
            not_lt.mp fun hlt ↦ hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt⟩)
          rcases sq_eq_one_iff.mp (hr ℓ) with hr1 | hrn1
          · rw [hr1] at hge ⊢
            linarith
          · have hfl := hfeas ℓ
            rw [hrn1] at hfl ⊢
            linarith
      · rw [hw, hsq_eq]
        exact Finset.single_le_sum
          (f := fun ℓ : Fin m ↦ (posPart (r ℓ * γ ℓ - r ℓ * xk)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓs)
      · intro hconst
        rw [hw]
        have hterm : ∀ ℓ : Fin m,
            (posPart (r ℓ * γ ℓ - r ℓ * xk)) ^ 2 = (xk - V.sup' hV γ) ^ 2 := fun ℓ ↦ by
          rcases hconst ℓ ℓs with ⟨hr_eq, hγ_eq⟩
          rw [hr_eq, hγ_eq, ← hsq_eq]
        simp [hterm]
    · have hw : hoffmanCoordProj r γ xfeas xk = V.inf' hV γ := by
        simp [hoffmanCoordProj, V, hV, hle]
      have hgt : xfeas < xk := not_le.mp hle
      have hV_prop : ∀ ℓ ∈ V, r ℓ = -1 ∧ γ ℓ < xk ∧ xfeas ≤ γ ℓ := fun ℓ hℓ ↦ by
        have hlt : r ℓ * xk < r ℓ * γ ℓ := (Finset.mem_filter.mp hℓ).2
        have hfl := hfeas ℓ
        rcases sq_eq_one_iff.mp (hr ℓ) with hr1 | hrn1
        · exfalso
          rw [hr1] at hlt hfl
          linarith
        · exact ⟨hrn1, by rw [hrn1] at hlt; linarith, by rw [hrn1] at hfl; linarith⟩
      have hw_ge : xfeas ≤ V.inf' hV γ :=
        Finset.le_inf' hV γ fun ℓ hℓ ↦ (hV_prop ℓ hℓ).2.2
      obtain ⟨ℓi, hℓi, hinf_eq⟩ := Finset.exists_mem_eq_inf' hV γ
      have hℓi_prop := hV_prop ℓi hℓi
      have hinf_lt : V.inf' hV γ < xk := by linarith [hℓi_prop.2.1]
      have hsq_eq : (xk - V.inf' hV γ) ^ 2 = (posPart (r ℓi * γ ℓi - r ℓi * xk)) ^ 2 := by
        have harg : r ℓi * γ ℓi - r ℓi * xk = xk - V.inf' hV γ := by
          rw [hℓi_prop.1, ← hinf_eq]
          ring
        rw [harg, posPart_eq_self_of_nonneg (by linarith)]
      refine ⟨?_, ?_, ?_⟩
      · intro ℓ
        rw [hw]
        by_cases hℓ : ℓ ∈ V
        · have hle_inf : V.inf' hV γ ≤ γ ℓ := Finset.inf'_le γ hℓ
          rw [(hV_prop ℓ hℓ).1]
          linarith
        · have hge : r ℓ * γ ℓ ≤ r ℓ * xk :=
            not_lt.mp fun hlt ↦ hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt⟩)
          rcases sq_eq_one_iff.mp (hr ℓ) with hr1 | hrn1
          · have hfl := hfeas ℓ
            rw [hr1] at hfl ⊢
            linarith
          · rw [hrn1] at hge ⊢
            linarith
      · rw [hw, hsq_eq]
        exact Finset.single_le_sum
          (f := fun ℓ : Fin m ↦ (posPart (r ℓ * γ ℓ - r ℓ * xk)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓi)
      · intro hconst
        rw [hw]
        have hterm : ∀ ℓ : Fin m,
            (posPart (r ℓ * γ ℓ - r ℓ * xk)) ^ 2 = (xk - V.inf' hV γ) ^ 2 := fun ℓ ↦ by
          rcases hconst ℓ ℓi with ⟨hr_eq, hγ_eq⟩
          rw [hr_eq, hγ_eq, ← hsq_eq]
        simp [hterm]
  · have hw : hoffmanCoordProj r γ xfeas xk = xk := by
      simp [hoffmanCoordProj, V, hV]
    refine ⟨?_, ?_, ?_⟩
    · intro ℓ
      rw [hw]
      exact not_lt.mp fun hlt ↦ hV ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt⟩⟩
    · rw [hw, sub_self, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · intro _
      rw [hw, sub_self, zero_pow two_ne_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Constructive polyhedral Hoffman error bound to the feasible set `{W | t ≤ A(W)}`:
whenever `(R^{(ℓ)}_{i,j})² = 1` on `Ω` and `{W | t ≤ A(W)}` is nonempty (witnessed by `Xfeas`),
every matrix `Xk` admits a feasible projection `W` agreeing with `Xk` outside `Ω` such that
`‖P_Ω(Xk - W)‖_F² ≤ ‖(t - A(Xk))⁺‖₂²` (and `m ‖P_Ω(Xk - W)‖_F² ≤ ‖(t - A(Xk))⁺‖₂²` whenever the
dither thresholds coincide across `ℓ : Fin m`, in particular for `m = 1`). -/
theorem hoffman_polyhedral_dist_le [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R Γ : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    {Xfeas : Matrix I J ℝ}
    (hfeas : oneBitThresholdVec Ω R Γ ≤ oneBitMCOp Ω R Xfeas)
    (Xk : Matrix I J ℝ) :
    let t := oneBitThresholdVec Ω R Γ
    ∃ W : Matrix I J ℝ,
      t ≤ oneBitMCOp Ω R W ∧
      (∀ i j, (i, j) ∉ Ω → W i j = Xk i j) ∧
      ‖maskProj (Ω : Set (I × J)) (Xk - W)‖ ^ 2 ≤
        ∑ p : Fin m × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2 ∧
      ((∀ ℓ₁ ℓ₂ : Fin m, R ℓ₁ = R ℓ₂ ∧ Γ ℓ₁ = Γ ℓ₂) →
        (m : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - W)‖ ^ 2 ≤
          ∑ p : Fin m × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2) := by
  classical
  intro t
  let W : Matrix I J ℝ := Matrix.of fun i j ↦
    if (i, j) ∈ Ω then
      hoffmanCoordProj (fun ℓ ↦ R ℓ i j) (fun ℓ ↦ Γ ℓ i j) (Xfeas i j) (Xk i j)
    else Xk i j
  have hsum_split :
      (∑ p : Fin m × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2) =
        ∑ ω ∈ Ω, ∑ ℓ : Fin m,
          (posPart (R ℓ ω.1 ω.2 * Γ ℓ ω.1 ω.2 - R ℓ ω.1 ω.2 * Xk ω.1 ω.2)) ^ 2 := by
    rw [Fintype.sum_prod_type_right, ← Finset.sum_coe_sort (s := Ω)]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only [t]
    rw [vecPosPart_apply, Pi.sub_apply, oneBitThresholdVec_apply, oneBitMCOp_apply]
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ℓ, ⟨⟨i, j⟩, hω⟩⟩
    dsimp only [t]
    rw [oneBitThresholdVec_apply, oneBitMCOp_apply]
    have hW : W i j =
        hoffmanCoordProj (fun ℓ ↦ R ℓ i j) (fun ℓ ↦ Γ ℓ i j) (Xfeas i j) (Xk i j) := by
      simp [W, hω]
    rw [hW]
    exact (hoffmanCoordProj_spec (fun ℓ ↦ R ℓ i j) (fun ℓ ↦ Γ ℓ i j)
      (fun ℓ ↦ hR ℓ (i, j) hω)
      (fun ℓ ↦ by
        have h := hfeas (ℓ, ⟨(i, j), hω⟩)
        simpa [oneBitThresholdVec_apply, oneBitMCOp_apply] using h)
      (Xk i j)).1 ℓ
  · intro i j hnot
    simp [W, hnot]
  · rw [sq_frobeniusNorm_maskProj_eq_sum, hsum_split]
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    have hW : W ω.1 ω.2 =
        hoffmanCoordProj (fun ℓ ↦ R ℓ ω.1 ω.2) (fun ℓ ↦ Γ ℓ ω.1 ω.2)
          (Xfeas ω.1 ω.2) (Xk ω.1 ω.2) := by
      simp [W, hω]
    rw [Matrix.sub_apply, hW]
    exact (hoffmanCoordProj_spec (fun ℓ ↦ R ℓ ω.1 ω.2) (fun ℓ ↦ Γ ℓ ω.1 ω.2)
      (fun ℓ ↦ hR ℓ ω hω)
      (fun ℓ ↦ by
        have h := hfeas (ℓ, ⟨ω, hω⟩)
        simpa [oneBitThresholdVec_apply, oneBitMCOp_apply] using h)
      (Xk ω.1 ω.2)).2.1
  · intro hconst
    rw [sq_frobeniusNorm_maskProj_eq_sum, Finset.mul_sum, hsum_split]
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    have hW : W ω.1 ω.2 =
        hoffmanCoordProj (fun ℓ ↦ R ℓ ω.1 ω.2) (fun ℓ ↦ Γ ℓ ω.1 ω.2)
          (Xfeas ω.1 ω.2) (Xk ω.1 ω.2) := by
      simp [W, hω]
    rw [Matrix.sub_apply, hW]
    exact (hoffmanCoordProj_spec (fun ℓ ↦ R ℓ ω.1 ω.2) (fun ℓ ↦ Γ ℓ ω.1 ω.2)
      (fun ℓ ↦ hR ℓ ω hω)
      (fun ℓ ↦ by
        have h := hfeas (ℓ, ⟨ω, hω⟩)
        simpa [oneBitThresholdVec_apply, oneBitMCOp_apply] using h)
      (Xk ω.1 ω.2)).2.2 fun ℓ₁ ℓ₂ ↦
        ⟨congrFun (congrFun (hconst ℓ₁ ℓ₂).1 ω.1) ω.2,
          congrFun (congrFun (hconst ℓ₁ ℓ₂).2 ω.1) ω.2⟩

open scoped Matrix.Norms.Frobenius in
/-- Unconditional OB-SVT-II polyhedral descent combining `obSvtII_residual_descent` and
`hoffman_polyhedral_dist_le`: there exists a feasible matrix `W` (`t ≤ A(W)`) agreeing with `Xk`
outside `Ω` such that `‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - δ_k² ‖P_Ω(Xk - W)‖_F²`. -/
theorem obSvtII_polyhedral_descent [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R Γ : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    {Xfeas : Matrix I J ℝ}
    (hfeas : oneBitThresholdVec Ω R Γ ≤ oneBitMCOp Ω R Xfeas)
    {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ)
    (hle : obSvtIIDual Ω R (oneBitThresholdVec Ω R Γ) δk yk1 Xk ≤ y) :
    let t := oneBitThresholdVec Ω R Γ
    let yk := obSvtIIDual Ω R t δk yk1 Xk
    ∃ W : Matrix I J ℝ,
      t ≤ oneBitMCOp Ω R W ∧
      (∀ i j, (i, j) ∉ Ω → W i j = Xk i j) ∧
      ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤
        (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) -
          δk ^ 2 * ‖maskProj (Ω : Set (I × J)) (Xk - W)‖ ^ 2 := by
  intro t yk
  obtain ⟨W, hW_feas, hW_out, hW_dist, _⟩ := hoffman_polyhedral_dist_le Ω R Γ hR hfeas Xk
  have hres := obSvtII_residual_descent Ω R t hδk yk1 y Xk hle
  have hscaled := mul_le_mul_of_nonneg_left hW_dist (sq_nonneg δk)
  exact ⟨W, hW_feas, hW_out, by linarith⟩

open scoped Matrix.Norms.Frobenius in
/-- Active-violation Hoffman lower bound (`\label{ghadboland1❤️}` in Appendix D):
when `(R^{(ℓ)}_{i,j})² = 1` on `Ω` and `A(X^{(k)}) ≤ A(X) ≤ t`,
`m ‖P_Ω(X^{(k)} - X)‖_F² ≤ ‖(t - A(X^{(k)}))⁺‖₂²`. -/
theorem hoffman_lower_bound_of_active_violation [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × Ω → ℝ) (Xk X : Matrix I J ℝ)
    (hviol : oneBitMCOp Ω R Xk ≤ oneBitMCOp Ω R X)
    (htight : oneBitMCOp Ω R X ≤ t) :
    (m : ℝ) * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 ≤
      ∑ p : Fin m × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2 := by
  rw [← sum_sq_oneBitMCOp_eq Ω R hR (Xk - X)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [oneBitMCOp_sub, Pi.sub_apply, vecPosPart_apply, Pi.sub_apply]
  have h1 : 0 ≤ oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p := sub_nonneg.mpr (hviol p)
  have h2 : oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p ≤ t p - oneBitMCOp Ω R Xk p :=
    sub_le_sub_right (htight p) _
  rw [posPart_eq_self_of_nonneg (h1.trans h2)]
  have hsq : (oneBitMCOp Ω R Xk p - oneBitMCOp Ω R X p) ^ 2 =
      (oneBitMCOp Ω R X p - oneBitMCOp Ω R Xk p) ^ 2 := by ring
  rw [hsq]
  exact pow_le_pow_left₀ h1 h2 2

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 4** on masked projections (`\label{ST_theo2}`, Appendix D
`\label{Stephania_3}`): under `obSvtIIDual Ω R t δk yk1 Xk ≤ y` and active constraint violation
`A(X^{(k)}) ≤ A(X) ≤ t`,
`‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - m δ_k² ‖P_Ω(X^{(k)} - X)‖_F²`. -/
theorem theorem4_obSvtII_convergence_maskProj [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × Ω → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × Ω → ℝ) (Xk X : Matrix I J ℝ)
    (hle : obSvtIIDual Ω R t δk yk1 Xk ≤ y)
    (hviol : oneBitMCOp Ω R Xk ≤ oneBitMCOp Ω R X)
    (htight : oneBitMCOp Ω R X ≤ t) :
    let yk := obSvtIIDual Ω R t δk yk1 Xk
    ∑ p : Fin m × Ω, (yk p - y p) ^ 2 ≤
      (∑ p : Fin m × Ω, (yk1 p - y p) ^ 2) -
        (m : ℝ) * δk ^ 2 * ‖maskProj (Ω : Set (I × J)) (Xk - X)‖ ^ 2 := by
  intro yk
  have hres := obSvtII_residual_descent Ω R t hδk yk1 y Xk hle
  have hhoff := hoffman_lower_bound_of_active_violation Ω R hR t Xk X hviol htight
  have hscaled := mul_le_mul_of_nonneg_left hhoff (sq_nonneg δk)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 4** under full observation `Ω = Finset.univ`:
`‖y^{(k)} - y‖₂² ≤ ‖y^{(k-1)} - y‖₂² - m δ_k² ‖X^{(k)} - X‖_F²`. -/
theorem theorem4_obSvtII_convergence [Fintype I] [Fintype J]
    (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ (Finset.univ : Finset (I × J)), (R ℓ ω.1 ω.2) ^ 2 = 1)
    (t : Fin m × (Finset.univ : Finset (I × J)) → ℝ) {δk : ℝ} (hδk : 0 ≤ δk)
    (yk1 y : Fin m × (Finset.univ : Finset (I × J)) → ℝ) (Xk X : Matrix I J ℝ)
    (hle : obSvtIIDual Finset.univ R t δk yk1 Xk ≤ y)
    (hviol : oneBitMCOp Finset.univ R Xk ≤ oneBitMCOp Finset.univ R X)
    (htight : oneBitMCOp Finset.univ R X ≤ t) :
    let yk := obSvtIIDual Finset.univ R t δk yk1 Xk
    ∑ p : Fin m × (Finset.univ : Finset (I × J)), (yk p - y p) ^ 2 ≤
      (∑ p : Fin m × (Finset.univ : Finset (I × J)), (yk1 p - y p) ^ 2) -
        (m : ℝ) * δk ^ 2 * ‖Xk - X‖ ^ 2 := by
  have h := theorem4_obSvtII_convergence_maskProj Finset.univ R hR t hδk yk1 y Xk X
    hle hviol htight
  simpa [Finset.coe_univ, maskProj_univ] using h

open scoped Matrix.Norms.Frobenius in
/-- `2 × 2` SVT-iterate counterexample for Theorem 4 (Appendix D `\label{Stephania_3}`, equation
`\eqref{ghadboland1❤️}`): constructs a `2 × 2` signal `Xtrue = diag(1, 0)`, dither
`Γ 0 = diag(1, -2)`, one-bit signs `R 0 = oneBitDataMatrix Set.univ Xtrue (Γ 0)`, threshold `τ = 1`,
step `δ_k = 1`, and SVT iterates `X^{(k)} = diag(1, -1) ≠ diag(1, 0) = X` such that `(X, y)` is a
KKT fixed point of `obSvtIDual`, both `X` and `X^{(k)}` satisfy `t ≤ A(·)`, and
`obSvtIIDual Finset.univ R t δ_k y^{(k-1)} X^{(k)} ≤ y`, yet `(t - A(X^{(k)}))⁺ = 0` so the strict
descent inequality of Theorem 4 fails (`4 ≤ 4 - 1` is false). -/
theorem exists_feasible_ne_violating_theorem4 :
    ∃ (Xtrue : Matrix (Fin 2) (Fin 2) ℝ)
      (Γ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (τ δk : ℝ)
      (yk1 y : Fin 1 × (Finset.univ : Finset (Fin 2 × Fin 2)) → ℝ),
      let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
      let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
      let t : Fin 1 × Ω → ℝ := oneBitThresholdVec Ω R Γ
      let Xk : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ yk1
      let X : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ y
      0 < τ ∧
      0 < δk ∧
      (∀ ℓ : Fin 1, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
      t ≤ oneBitMCOp Ω R X ∧
      t ≤ oneBitMCOp Ω R Xk ∧
      obSvtIDual Ω R t δk y X = y ∧
      obSvtIIDual Ω R t δk yk1 Xk ≤ y ∧
      Xk ≠ X ∧
      ¬ (∑ p : Fin 1 × Ω, (obSvtIIDual Ω R t δk yk1 Xk p - y p) ^ 2 ≤
          (∑ p : Fin 1 × Ω, (yk1 p - y p) ^ 2) -
            (1 : ℝ) * δk ^ 2 * ‖Xk - X‖ ^ 2) := by
  let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
  let Xtrue : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let Γ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(1 : ℝ), -2]
  let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
  let t : Fin 1 × Ω → ℝ := oneBitThresholdVec Ω R Γ
  let yk1 : Fin 1 × Ω → ℝ := fun p ↦
    if p.2.1 = (0, 0) then 2 else if p.2.1 = (1, 1) then -2 else 0
  let y : Fin 1 × Ω → ℝ := fun p ↦ if p.2.1 = (0, 0) then 2 else 0
  have hR_one : ∀ ℓ : Fin 1, ∀ i j : Fin 2, R ℓ i j = 1 := fun ℓ i j ↦ by
    change oneBitDataMatrix Set.univ Xtrue (Γ ℓ) i j = 1
    rw [oneBitDataMatrix_apply_of_mem _ _ (Set.mem_univ _)]
    refine oneBitSign_of_nonneg ?_
    fin_cases ℓ; fin_cases i <;> fin_cases j <;> norm_num [Xtrue, Γ]
  have hadj_yk1 : oneBitMCAdjoint Ω R yk1 = Matrix.diagonal ![(2 : ℝ), -2] := by
    ext i j
    rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fintype.sum_unique, hR_one, one_mul, yk1]
    fin_cases i <;> fin_cases j <;> norm_num
  have hadj_y : oneBitMCAdjoint Ω R y = Matrix.diagonal ![(2 : ℝ), 0] := by
    ext i j
    rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fintype.sum_unique, hR_one, one_mul, y]
    fin_cases i <;> fin_cases j <;> norm_num
  have hXk : obSvtIPrimal Ω R 1 yk1 = Matrix.diagonal ![(1 : ℝ), -1] := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R zero_le_one yk1 hadj_yk1]
    congr 1; funext i; fin_cases i <;> norm_num [Real.softThreshold_def]
  have hX : obSvtIPrimal Ω R 1 y = Matrix.diagonal ![(1 : ℝ), 0] := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R zero_le_one y hadj_y]
    congr 1; funext i; fin_cases i <;> norm_num [Real.softThreshold_def]
  have hfeas_X : t ≤ oneBitMCOp Ω R (obSvtIPrimal Ω R 1 y) := by
    rintro ⟨ℓ, ⟨⟨i, j⟩, hω⟩⟩
    dsimp only [t]
    rw [hX, oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j]
    fin_cases ℓ; fin_cases i <;> fin_cases j <;> norm_num [Γ]
  have hfeas_Xk : t ≤ oneBitMCOp Ω R (obSvtIPrimal Ω R 1 yk1) := by
    rintro ⟨ℓ, ⟨⟨i, j⟩, hω⟩⟩
    dsimp only [t]
    rw [hXk, oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j]
    fin_cases ℓ; fin_cases i <;> fin_cases j <;> norm_num [Γ]
  have hyk_eq : obSvtIIDual Ω R t 1 yk1 (obSvtIPrimal Ω R 1 yk1) = yk1 :=
    (obSvtIIDual_eq_self_iff Ω R t zero_lt_one yk1 _).mpr hfeas_Xk
  refine ⟨Xtrue, Γ, 1, 1, yk1, y, zero_lt_one, zero_lt_one, ?_, hfeas_X, hfeas_Xk, ?_, ?_, ?_, ?_⟩
  · intro ℓ ω _
    dsimp only [R]
    have h1 : R ℓ ω.1 ω.2 = 1 := hR_one ℓ ω.1 ω.2
    dsimp only [R] at h1
    rw [h1, one_pow]
  · refine obSvtIDual_eq_self_of_kkt Ω R t zero_le_one _ y ?_ hfeas_X ?_
    · rintro ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
      fin_cases i <;> fin_cases j <;> norm_num [y]
    · rintro ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
      dsimp only [t]
      rw [hX, oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j]
      fin_cases ℓ; fin_cases i <;> fin_cases j <;> norm_num [y, Γ]
  · rw [hyk_eq]
    rintro ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    fin_cases i <;> fin_cases j <;> norm_num [yk1, y]
  · intro h_eq
    rw [hXk, hX] at h_eq
    have h11 := congrFun (congrFun h_eq 1) 1
    norm_num at h11
  · rw [hyk_eq]
    have hdiff : obSvtIPrimal Ω R 1 yk1 - obSvtIPrimal Ω R 1 y =
        Matrix.diagonal ![(0 : ℝ), -1] := by
      rw [hXk, hX]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hdiff, sq_frobeniusNorm_diagonal_fin2]
    norm_num

end Theorem4ObSvtII

/-! ### 3. Lemma 1: Primal Error from Dual Error -/

section Lemma1PrimalDual

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {m : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- Non-expansiveness of the OB-SVT primal step (`\label{ST-AR1}`, `\label{kvm_20}`
in Appendix F):
`‖obSvtIPrimal Ω R τ y^{(k-1)} - obSvtIPrimal Ω R τ y‖_F² ≤ ‖A*(y^{(k-1)}) - A*(y)‖_F²`. -/
theorem sq_frobeniusNorm_obSvtIPrimal_sub_le_adjoint
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (τ : ℝ)
    (yk1 y : Fin m × Ω → ℝ) :
    ‖obSvtIPrimal Ω R τ yk1 - obSvtIPrimal Ω R τ y‖ ^ 2 ≤
      ‖oneBitMCAdjoint Ω R yk1 - oneBitMCAdjoint Ω R y‖ ^ 2 := by
  rw [obSvtIPrimal_def, obSvtIPrimal_def]
  have hlip := Matrix.frobenius_norm_singularValueThreshold_sub_le τ
    (oneBitMCAdjoint Ω R yk1) (oneBitMCAdjoint Ω R y)
  exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

open scoped Matrix.Norms.Frobenius in
/-- Primal-to-dual error bound for the unscaled adjoint update `X^{(k)} = D_τ(A*(y^{(k-1)}))`
(`σ_max²(A*) = m`):
`‖obSvtIPrimal Ω R τ y^{(k-1)} - obSvtIPrimal Ω R τ y‖_F² ≤ m ‖y^{(k-1)} - y‖₂²`. -/
theorem lemma1_obSvtIPrimal_sub_sq_le
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (τ : ℝ) (yk1 y : Fin m × Ω → ℝ) :
    ‖obSvtIPrimal Ω R τ yk1 - obSvtIPrimal Ω R τ y‖ ^ 2 ≤
      (m : ℝ) * ∑ p : Fin m × Ω, (yk1 p - y p) ^ 2 := by
  refine (sq_frobeniusNorm_obSvtIPrimal_sub_le_adjoint Ω R τ yk1 y).trans ?_
  rw [← oneBitMCAdjoint_sub]
  exact sq_frobeniusNorm_oneBitMCAdjoint_le Ω R hR (yk1 - y)

open scoped Matrix.Norms.Frobenius in
/-- **Lemma 1** (`\label{St_lemma}`,
`\label{StephanieEamaz}` in Appendix F): for `0 < m` and unit signs on `Ω`, when the primal SVT
step is applied to the Moore–Penrose pseudoinverse `B† = (1 / m) Bᵀ` (`oneBitMCPseudoinv`),
`‖D_τ(B†(y^{(k-1)})) - D_τ(B†(y))‖_F² ≤ (1 / m) ‖y^{(k-1)} - y‖₂²`. -/
theorem lemma1_pseudoinv_sub_sq_le (hm : 0 < m)
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (τ : ℝ) (yk1 y : Fin m × Ω → ℝ) :
    ‖Matrix.singularValueThreshold τ (oneBitMCPseudoinv Ω R yk1) -
        Matrix.singularValueThreshold τ (oneBitMCPseudoinv Ω R y)‖ ^ 2 ≤
      (1 / (m : ℝ)) * ∑ p : Fin m × Ω, (yk1 p - y p) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlip := Matrix.frobenius_norm_singularValueThreshold_sub_le τ
    (oneBitMCPseudoinv Ω R yk1) (oneBitMCPseudoinv Ω R y)
  refine (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans ?_
  rw [← oneBitMCPseudoinv_sub, oneBitMCPseudoinv_def, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow]
  calc ((m : ℝ) ^ 2)⁻¹ * ‖oneBitMCAdjoint Ω R (yk1 - y)‖ ^ 2
      ≤ ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) * ∑ p : Fin m × Ω, ((yk1 - y) p) ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_frobeniusNorm_oneBitMCAdjoint_le Ω R hR (yk1 - y))
          (by positivity)
    _ = (1 / (m : ℝ)) * ∑ p : Fin m × Ω, (yk1 p - y p) ^ 2 := by
        simp only [Pi.sub_apply]
        field_simp [hm0]

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_oneBitMCAdjoint {I J : Type*} {m : ℕ}
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) :
    Continuous (oneBitMCAdjoint Ω R) := by
  classical
  change Continuous (fun y i j ↦ oneBitMCAdjoint Ω R y i j)
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  have hfun : (fun y : Fin m × Ω → ℝ ↦ oneBitMCAdjoint Ω R y i j) =
      fun y ↦ if h : (i, j) ∈ Ω then ∑ ℓ : Fin m, R ℓ i j * y (ℓ, ⟨(i, j), h⟩) else 0 := by
    funext y
    exact oneBitMCAdjoint_apply Ω R y i j
  rw [hfun]
  by_cases h : (i, j) ∈ Ω
  · simp only [h, ↓reduceDIte]
    exact continuous_finset_sum' Finset.univ fun ℓ _ ↦
      continuous_const.mul (continuous_apply ((ℓ, ⟨(i, j), h⟩) : Fin m × Ω))
  · simp only [h, ↓reduceDIte]
    exact continuous_const

private lemma continuous_oneBitMCPseudoinv {I J : Type*} {m : ℕ}
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) :
    Continuous (oneBitMCPseudoinv Ω R) := by
  have hfun : oneBitMCPseudoinv Ω R = fun y ↦ (m : ℝ)⁻¹ • oneBitMCAdjoint Ω R y :=
    funext (oneBitMCPseudoinv_def Ω R)
  rw [hfun]
  exact (continuous_oneBitMCAdjoint Ω R).const_smul (m : ℝ)⁻¹

omit [DecidableEq J] in
private lemma aestronglyMeasurable_sq_frobeniusNorm_diff
    {Θ α : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [TopologicalSpace α] {F : α → Matrix I J ℝ} (hF : Continuous F)
    {g₁ g₂ : Θ → α} (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ) :
    AEStronglyMeasurable
      (fun θ ↦ ∑ i : I, ∑ j : J, (F (g₁ θ) i j - F (g₂ θ) i j) ^ 2) μ := by
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  have h1 : Continuous (fun v : α ↦ F v i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hF)
  exact ((h1.comp_aestronglyMeasurable hg₁).sub (h1.comp_aestronglyMeasurable hg₂)).pow 2

open scoped Matrix.Norms.Frobenius in
/-- Bochner expectation version of **Lemma 1** (`OB-MC-ver02.tex`, line 1071) for the
pseudoinverse-scaled SVT update: for `0 < m` and measurable/integrable random dual iterates
`yk1, y : Θ → Fin m × Ω → ℝ`,
`E[‖D_τ(B†(y^{(k-1)})) - D_τ(B†(y))‖_F²] ≤ (1 / m) E[‖y^{(k-1)} - y‖₂²]`. -/
theorem lemma1_pseudoinv_expectation_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    (hm : 0 < m) (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (τ : ℝ) {yk1 y : Θ → Fin m × Ω → ℝ}
    (hyk1 : AEStronglyMeasurable yk1 μ) (hy : AEStronglyMeasurable y μ)
    (hint : Integrable (fun θ ↦ ∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) μ) :
    (∫ θ, ‖Matrix.singularValueThreshold τ (oneBitMCPseudoinv Ω R (yk1 θ)) -
        Matrix.singularValueThreshold τ (oneBitMCPseudoinv Ω R (y θ))‖ ^ 2 ∂μ) ≤
      (1 / (m : ℝ)) * ∫ θ, (∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) ∂μ := by
  let F : (Fin m × Ω → ℝ) → Matrix I J ℝ :=
    fun v ↦ Matrix.singularValueThreshold τ (oneBitMCPseudoinv Ω R v)
  have hF_cont : Continuous F :=
    (Matrix.continuous_singularValueThreshold τ).comp (continuous_oneBitMCPseudoinv Ω R)
  have hmeas_sum : AEStronglyMeasurable
      (fun θ ↦ ∑ i : I, ∑ j : J, (F (yk1 θ) i j - F (y θ) i j) ^ 2) μ :=
    aestronglyMeasurable_sq_frobeniusNorm_diff hF_cont hyk1 hy
  have hnorm_eq : (fun θ ↦ ‖F (yk1 θ) - F (y θ)‖ ^ 2) =
      fun θ ↦ ∑ i : I, ∑ j : J, (F (yk1 θ) i j - F (y θ) i j) ^ 2 := by
    funext θ
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, sq]
  have hmeas : AEStronglyMeasurable (fun θ ↦ ‖F (yk1 θ) - F (y θ)‖ ^ 2) μ := by
    rw [hnorm_eq]; exact hmeas_sum
  have hbound : ∀ θ, ‖F (yk1 θ) - F (y θ)‖ ^ 2 ≤
      (1 / (m : ℝ)) * ∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2 := fun θ ↦
    lemma1_pseudoinv_sub_sq_le hm Ω R hR τ (yk1 θ) (y θ)
  have hint_rhs : Integrable
      (fun θ ↦ (1 / (m : ℝ)) * ∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) μ :=
    hint.const_mul (1 / (m : ℝ))
  have hint_lhs : Integrable (fun θ ↦ ‖F (yk1 θ) - F (y θ)‖ ^ 2) μ :=
    hint_rhs.mono' hmeas (Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound θ)
  calc (∫ θ, ‖F (yk1 θ) - F (y θ)‖ ^ 2 ∂μ)
      ≤ ∫ θ, (1 / (m : ℝ)) * (∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs (Filter.Eventually.of_forall hbound)
    _ = (1 / (m : ℝ)) * ∫ θ, (∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) ∂μ :=
        integral_const_mul _ _

open scoped Matrix.Norms.Frobenius in
/-- Bochner expectation version of the primal-to-dual bound for the unscaled adjoint update
`obSvtIPrimal` (`OB-MC-ver02.tex`, line 1071):
`E[‖obSvtIPrimal Ω R τ (y^{(k-1)}) - obSvtIPrimal Ω R τ y‖_F²] ≤ m E[‖y^{(k-1)} - y‖₂²]`. -/
theorem lemma1_obSvtIPrimal_expectation_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (hR : ∀ ℓ : Fin m, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1)
    (τ : ℝ) {yk1 y : Θ → Fin m × Ω → ℝ}
    (hyk1 : AEStronglyMeasurable yk1 μ) (hy : AEStronglyMeasurable y μ)
    (hint : Integrable (fun θ ↦ ∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) μ) :
    (∫ θ, ‖obSvtIPrimal Ω R τ (yk1 θ) - obSvtIPrimal Ω R τ (y θ)‖ ^ 2 ∂μ) ≤
      (m : ℝ) * ∫ θ, (∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) ∂μ := by
  have hF_eq : obSvtIPrimal Ω R τ =
      fun v ↦ Matrix.singularValueThreshold τ (oneBitMCAdjoint Ω R v) :=
    funext (obSvtIPrimal_def Ω R τ)
  have hF_cont : Continuous (obSvtIPrimal Ω R τ) := by
    rw [hF_eq]
    exact (Matrix.continuous_singularValueThreshold τ).comp (continuous_oneBitMCAdjoint Ω R)
  have hmeas_sum : AEStronglyMeasurable
      (fun θ ↦ ∑ i : I, ∑ j : J,
        (obSvtIPrimal Ω R τ (yk1 θ) i j - obSvtIPrimal Ω R τ (y θ) i j) ^ 2) μ :=
    aestronglyMeasurable_sq_frobeniusNorm_diff hF_cont hyk1 hy
  have hnorm_eq :
      (fun θ ↦ ‖obSvtIPrimal Ω R τ (yk1 θ) - obSvtIPrimal Ω R τ (y θ)‖ ^ 2) =
        fun θ ↦ ∑ i : I, ∑ j : J,
          (obSvtIPrimal Ω R τ (yk1 θ) i j - obSvtIPrimal Ω R τ (y θ) i j) ^ 2 := by
    funext θ
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, sq]
  have hmeas : AEStronglyMeasurable
      (fun θ ↦ ‖obSvtIPrimal Ω R τ (yk1 θ) - obSvtIPrimal Ω R τ (y θ)‖ ^ 2) μ := by
    rw [hnorm_eq]; exact hmeas_sum
  have hbound : ∀ θ, ‖obSvtIPrimal Ω R τ (yk1 θ) - obSvtIPrimal Ω R τ (y θ)‖ ^ 2 ≤
      (m : ℝ) * ∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2 := fun θ ↦
    lemma1_obSvtIPrimal_sub_sq_le Ω R hR τ (yk1 θ) (y θ)
  have hint_rhs : Integrable
      (fun θ ↦ (m : ℝ) * ∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) μ :=
    hint.const_mul (m : ℝ)
  have hint_lhs : Integrable
      (fun θ ↦ ‖obSvtIPrimal Ω R τ (yk1 θ) - obSvtIPrimal Ω R τ (y θ)‖ ^ 2) μ :=
    hint_rhs.mono' hmeas (Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound θ)
  calc (∫ θ, ‖obSvtIPrimal Ω R τ (yk1 θ) - obSvtIPrimal Ω R τ (y θ)‖ ^ 2 ∂μ)
      ≤ ∫ θ, (m : ℝ) * (∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) ∂μ :=
        integral_mono_ae hint_lhs hint_rhs (Filter.Eventually.of_forall hbound)
    _ = (m : ℝ) * ∫ θ, (∑ p : Fin m × Ω, (yk1 θ p - y θ p) ^ 2) ∂μ :=
        integral_const_mul _ _

open scoped Matrix.Norms.Frobenius in
/-- `2 × 2` SVT-iterate counterexample for Lemma 1 (Appendix F `\label{Stephania_5}`, line 1718):
on `Matrix (Fin 2) (Fin 2) ℝ` with `m = 2` dither sequences and `τ = 1 > 0`, the unscaled adjoint
primal iterates `X^{(k)} = obSvtIPrimal Ω R τ y^{(k-1)} = diag(3, 0)` and
`X = obSvtIPrimal Ω R τ y = diag(1, 0)` (at KKT fixed point `(X, y)`) satisfy
`‖X^{(k)} - X‖_F² = 4 > 1 = (1 / 2) ‖y^{(k-1)} - y‖₂²`. -/
theorem exists_obSvtIPrimal_violating_lemma1_inv_m :
    ∃ (Xtrue : Matrix (Fin 2) (Fin 2) ℝ)
      (Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (τ : ℝ)
      (yk1 y : Fin 2 × (Finset.univ : Finset (Fin 2 × Fin 2)) → ℝ),
      let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
      let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
      let t : Fin 2 × Ω → ℝ := oneBitThresholdVec Ω R Γ
      let Xk : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ yk1
      let X : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ y
      0 < τ ∧
      (∀ ℓ : Fin 2, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
      (∀ p, 0 ≤ yk1 p) ∧
      (∀ p, 0 ≤ y p) ∧
      t ≤ oneBitMCOp Ω R X ∧
      obSvtIDual Ω R t (1 / 2 : ℝ) y X = y ∧
      Xk ≠ X ∧
      ¬ (‖Xk - X‖ ^ 2 ≤
          (1 / (2 : ℝ)) * ∑ p : Fin 2 × Ω, (yk1 p - y p) ^ 2) := by
  let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
  let Xtrue : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(1 : ℝ), 0]
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
  let t : Fin 2 × Ω → ℝ := oneBitThresholdVec Ω R Γ
  let yk1 : Fin 2 × Ω → ℝ := fun p ↦ if p.2.1 = (0, 0) then 2 else 0
  let y : Fin 2 × Ω → ℝ := fun p ↦ if p.2.1 = (0, 0) then 1 else 0
  have hR_one : ∀ ℓ : Fin 2, ∀ i j : Fin 2, R ℓ i j = 1 := fun ℓ i j ↦ by
    change oneBitDataMatrix Set.univ Xtrue (Γ ℓ) i j = 1
    rw [oneBitDataMatrix_apply_of_mem _ _ (Set.mem_univ _)]
    refine oneBitSign_of_nonneg ?_
    fin_cases i <;> fin_cases j <;> norm_num [Xtrue, Γ]
  have hadj_yk1 : oneBitMCAdjoint Ω R yk1 = Matrix.diagonal ![(4 : ℝ), 0] := by
    ext i j
    rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fin.sum_univ_two, hR_one, one_mul, yk1]
    fin_cases i <;> fin_cases j <;> norm_num
  have hadj_y : oneBitMCAdjoint Ω R y = Matrix.diagonal ![(2 : ℝ), 0] := by
    ext i j
    rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fin.sum_univ_two, hR_one, one_mul, y]
    fin_cases i <;> fin_cases j <;> norm_num
  have hXk : obSvtIPrimal Ω R 1 yk1 = Matrix.diagonal ![(3 : ℝ), 0] := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R zero_le_one yk1 hadj_yk1]
    congr 1; funext i; fin_cases i <;> norm_num [Real.softThreshold_def]
  have hX : obSvtIPrimal Ω R 1 y = Matrix.diagonal ![(1 : ℝ), 0] := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R zero_le_one y hadj_y]
    congr 1; funext i; fin_cases i <;> norm_num [Real.softThreshold_def]
  have ht_eq : t = oneBitMCOp Ω R (obSvtIPrimal Ω R 1 y) := by
    ext ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    dsimp only [t]
    rw [hX, oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j]
  have hy_nn : ∀ p : Fin 2 × Ω, 0 ≤ y p := fun ⟨_, ⟨⟨i, j⟩, _⟩⟩ ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [y]
  refine ⟨Xtrue, Γ, 1, yk1, y, zero_lt_one, ?_, ?_, hy_nn, ht_eq.le, ?_, ?_, ?_⟩
  · intro ℓ ω _
    dsimp only [R]
    have h1 : R ℓ ω.1 ω.2 = 1 := hR_one ℓ ω.1 ω.2
    dsimp only [R] at h1
    rw [h1, one_pow]
  · rintro ⟨_, ⟨⟨i, j⟩, _⟩⟩
    fin_cases i <;> fin_cases j <;> norm_num [yk1]
  · refine obSvtIDual_eq_self_of_kkt Ω R t (by norm_num) _ y hy_nn ht_eq.le fun p ↦ ?_
    rw [← ht_eq, sub_self, mul_zero]
  · intro h_eq
    rw [hXk, hX] at h_eq
    have h00 := congrFun (congrFun h_eq 0) 0
    norm_num at h00
  · have hdiff : obSvtIPrimal Ω R 1 yk1 - obSvtIPrimal Ω R 1 y =
        Matrix.diagonal ![(2 : ℝ), 0] := by
      rw [hXk, hX]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hsum_y : (∑ p : Fin 2 × Ω, (yk1 p - y p) ^ 2) = 2 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ ℓ : Fin 2,
          (∑ ω : Ω, (yk1 (ℓ, ω) - y (ℓ, ω)) ^ 2) = 1 := fun ℓ ↦ by
        rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : Fin 2 × Fin 2 ↦ Finset.mem_univ x)
          (fun ω : Ω ↦ (yk1 (ℓ, ω) - y (ℓ, ω)) ^ 2)
          (fun ω ↦ (yk1 (ℓ, ⟨ω, Finset.mem_univ ω⟩) - y (ℓ, ⟨ω, Finset.mem_univ ω⟩)) ^ 2)
          (fun ⟨_, _⟩ ↦ rfl), Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, yk1, y]
        norm_num
      rw [Fin.sum_univ_two, hinner 0]
      norm_num
    rw [hdiff, sq_frobeniusNorm_diagonal_fin2, hsum_y]
    norm_num

end Lemma1PrimalDual

/-! ### 4. Joint `2 × 2` Intended-Domain Non-Vacuity Witness -/

section NonVacuity

open scoped Matrix.Norms.Frobenius in
/-- Joint `2 × 2` intended-domain non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ` with `m = 2`
dither sequences, threshold `τ = 1 > 0`, and step size `δ_k = 1 / 2 ∈ (0, 2 / 2)`: constructs a
rank-`1` target `X = diag(1, 0)` and a distinct nonzero SVT iterate `X^{(k)} = diag(1/2, 0)`
simultaneously satisfying all hypotheses (and strict dual-error contraction conclusions) of
`theorem3_obSvtI_convergence` (via `obSvtIDual_eq_self_of_kkt`), `theorem4_obSvtII_convergence`
(with active violation `A(X^{(k)}) ≤ A(X) ≤ t`), `hoffman_polyhedral_dist_le`, and
`lemma1_pseudoinv_sub_sq_le`. -/
theorem convergence_twoByTwo_nonvacuity :
    ∃ (Xtrue : Matrix (Fin 2) (Fin 2) ℝ)
      (Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (τ δk : ℝ)
      (yk1 y : Fin 2 × (Finset.univ : Finset (Fin 2 × Fin 2)) → ℝ),
      let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
      let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
      let t : Fin 2 × Ω → ℝ := oneBitThresholdVec Ω R Γ
      let Xk : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ yk1
      let X : Matrix (Fin 2) (Fin 2) ℝ := obSvtIPrimal Ω R τ y
      let ykI : Fin 2 × Ω → ℝ := obSvtIDual Ω R t δk yk1 Xk
      let ykII : Fin 2 × Ω → ℝ := obSvtIIDual Ω R t δk yk1 Xk
      X = Xtrue ∧
      X.rank = 1 ∧
      Xk ≠ 0 ∧
      Xk ≠ X ∧
      0 < τ ∧
      0 < δk ∧
      δk < 2 / (2 : ℝ) ∧
      0 < 2 * δk - δk ^ 2 * (2 : ℝ) ∧
      (∀ ℓ : Fin 2, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
      (∀ p, 0 ≤ y p) ∧
      t ≤ oneBitMCOp Ω R X ∧
      (∀ p, y p * (t p - oneBitMCOp Ω R X p) = 0) ∧
      obSvtIDual Ω R t δk y X = y ∧
      obSvtIIDual Ω R t δk yk1 Xk ≤ y ∧
      oneBitMCOp Ω R Xk ≤ oneBitMCOp Ω R X ∧
      oneBitMCOp Ω R X ≤ t ∧
      (∑ p : Fin 2 × Ω, (ykI p - y p) ^ 2 < ∑ p : Fin 2 × Ω, (yk1 p - y p) ^ 2) ∧
      (∑ p : Fin 2 × Ω, (ykII p - y p) ^ 2 < ∑ p : Fin 2 × Ω, (yk1 p - y p) ^ 2) ∧
      (∃ W : Matrix (Fin 2) (Fin 2) ℝ,
        t ≤ oneBitMCOp Ω R W ∧
        ‖maskProj (Ω : Set (Fin 2 × Fin 2)) (Xk - W)‖ ^ 2 ≤
          ∑ p : Fin 2 × Ω, (vecPosPart (t - oneBitMCOp Ω R Xk) p) ^ 2) ∧
      ‖Matrix.singularValueThreshold τ (oneBitMCPseudoinv Ω R yk1) -
          Matrix.singularValueThreshold τ (oneBitMCPseudoinv Ω R y)‖ ^ 2 ≤
        (1 / (2 : ℝ)) * ∑ p : Fin 2 × Ω, (yk1 p - y p) ^ 2 := by
  let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
  let Xtrue : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(1 : ℝ), 0]
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ℓ ↦ oneBitDataMatrix (Set.univ : Set (Fin 2 × Fin 2)) Xtrue (Γ ℓ)
  let t : Fin 2 × Ω → ℝ := oneBitThresholdVec Ω R Γ
  let yk1 : Fin 2 × Ω → ℝ := fun p ↦ if p.2.1 = (0, 0) then (3 / 4 : ℝ) else 0
  let y : Fin 2 × Ω → ℝ := fun p ↦ if p.2.1 = (0, 0) then 1 else 0
  have hR_one : ∀ ℓ : Fin 2, ∀ i j : Fin 2, R ℓ i j = 1 := fun ℓ i j ↦ by
    change oneBitDataMatrix Set.univ Xtrue (Γ ℓ) i j = 1
    rw [oneBitDataMatrix_apply_of_mem _ _ (Set.mem_univ _)]
    refine oneBitSign_of_nonneg ?_
    fin_cases i <;> fin_cases j <;> norm_num [Xtrue, Γ]
  have hR_sq : ∀ ℓ : Fin 2, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1 := fun ℓ ω _ ↦ by
    rw [hR_one ℓ ω.1 ω.2, one_pow]
  have hadj_yk1 : oneBitMCAdjoint Ω R yk1 = Matrix.diagonal ![(3 / 2 : ℝ), 0] := by
    ext i j
    rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fin.sum_univ_two, hR_one, one_mul, yk1]
    fin_cases i <;> fin_cases j <;> norm_num
  have hadj_y : oneBitMCAdjoint Ω R y = Matrix.diagonal ![(2 : ℝ), 0] := by
    ext i j
    rw [oneBitMCAdjoint_apply]
    simp only [Ω, Finset.mem_univ, ↓reduceDIte, Fin.sum_univ_two, hR_one, one_mul, y]
    fin_cases i <;> fin_cases j <;> norm_num
  have hXk : obSvtIPrimal Ω R 1 yk1 = Matrix.diagonal ![(1 / 2 : ℝ), 0] := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R zero_le_one yk1 hadj_yk1]
    congr 1; funext i; fin_cases i <;> norm_num [Real.softThreshold_def]
  have hX : obSvtIPrimal Ω R 1 y = Xtrue := by
    rw [obSvtIPrimal_eq_diagonal_fin2 Ω R zero_le_one y hadj_y]
    congr 1; funext i; fin_cases i <;> norm_num [Real.softThreshold_def]
  have ht_eq : oneBitMCOp Ω R (obSvtIPrimal Ω R 1 y) = t := by
    ext ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    dsimp only [t]
    rw [hX, oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j]
  have hy_nn : ∀ p : Fin 2 × Ω, 0 ≤ y p := fun ⟨_, ⟨⟨i, j⟩, _⟩⟩ ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [y]
  have hcomp : ∀ p : Fin 2 × Ω, y p * (t p - oneBitMCOp Ω R (obSvtIPrimal Ω R 1 y) p) = 0 :=
    fun p ↦ by rw [ht_eq, sub_self, mul_zero]
  have hfixed : obSvtIDual Ω R t (1 / 2) y (obSvtIPrimal Ω R 1 y) = y :=
    obSvtIDual_eq_self_of_kkt Ω R t (by norm_num) _ y hy_nn ht_eq.symm.le hcomp
  have hviol : oneBitMCOp Ω R (obSvtIPrimal Ω R 1 yk1) ≤
      oneBitMCOp Ω R (obSvtIPrimal Ω R 1 y) := by
    rintro ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    rw [hXk, hX, oneBitMCOp_apply, oneBitMCOp_apply, hR_one ℓ i j]
    fin_cases i <;> fin_cases j <;> norm_num [Xtrue]
  have hle_II : obSvtIIDual Ω R t (1 / 2) yk1 (obSvtIPrimal Ω R 1 yk1) ≤ y := by
    rintro ⟨ℓ, ⟨⟨i, j⟩, _⟩⟩
    dsimp only [t]
    rw [obSvtIIDual_apply, hXk, oneBitThresholdVec_apply, oneBitMCOp_apply, hR_one ℓ i j]
    fin_cases i <;> fin_cases j <;> norm_num [yk1, y, Γ, posPart_def]
  have hnorm_pos : 0 < ‖obSvtIPrimal Ω R 1 yk1 - obSvtIPrimal Ω R 1 y‖ ^ 2 := by
    have hdiff : obSvtIPrimal Ω R 1 yk1 - obSvtIPrimal Ω R 1 y =
        Matrix.diagonal ![(-1 / 2 : ℝ), 0] := by
      rw [hXk, hX]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Xtrue]
    rw [hdiff, sq_frobeniusNorm_diagonal_fin2]
    norm_num
  have hstep_pos : 0 < 2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 * (2 : ℝ) :=
    two_mul_sub_sq_mul_pos (by decide : 0 < 2) (by norm_num) (by norm_num)
  refine ⟨Xtrue, Γ, 1, (1 / 2 : ℝ), yk1, y, hX, ?_, ?_, ?_, zero_lt_one,
    by norm_num, by norm_num, hstep_pos, hR_sq, hy_nn, ht_eq.symm.le, hcomp, hfixed,
    hle_II, hviol, ht_eq.le, ?_, ?_, ?_,
    lemma1_pseudoinv_sub_sq_le (by decide : 0 < 2) Ω R hR_sq 1 yk1 y⟩
  · rw [hX, Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![(1 : ℝ), 0] : Fin 2 → ℝ) i ≠ 0) =
        {(0 : Fin 2)} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; rfl
  · intro h0
    rw [hXk] at h0
    have h00 := congrFun (congrFun h0 0) 0
    norm_num at h00
  · intro h_eq
    rw [hXk, hX] at h_eq
    have h00 := congrFun (congrFun h_eq 0) 0
    norm_num [Xtrue] at h00
  · have hthm3 := theorem3_obSvtI_convergence Ω R hR_sq t 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      yk1 y hfixed
    have hpos := mul_pos hstep_pos hnorm_pos
    linarith
  · have hthm4 := theorem4_obSvtII_convergence R hR_sq t (by norm_num : (0 : ℝ) ≤ 1 / 2)
      yk1 y (obSvtIPrimal Ω R 1 yk1) (obSvtIPrimal Ω R 1 y) hle_II hviol ht_eq.le
    have hpos : 0 < (2 : ℝ) * (1 / 2 : ℝ) ^ 2 *
        ‖obSvtIPrimal Ω R 1 yk1 - obSvtIPrimal Ω R 1 y‖ ^ 2 := by positivity
    linarith
  · obtain ⟨W, hW_feas, _, hW_dist, _⟩ :=
      hoffman_polyhedral_dist_le Ω R Γ hR_sq ht_eq.symm.le (obSvtIPrimal Ω R 1 yk1)
    exact ⟨W, hW_feas, hW_dist⟩

end NonVacuity

end Papers.arxiv_2310_03224
