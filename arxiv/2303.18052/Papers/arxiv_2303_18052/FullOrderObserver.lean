module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2303_18052.FullOrderExistence
public import Papers.arxiv_2303_18052.Preliminaries

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Full-Order Sliding Mode Observer Well-Posedness and Exponential Convergence

Formalization of the well-posedness (uniqueness and growth-free observer existence) and exponential
convergence results in Section 3 of Samir Adly and Ba Khiet Le, *Sliding Mode Observer for
Set-valued Lur'e Systems and Chattering Removing* (`arXiv:2303.18052v2`):

1. **Quadratic Lyapunov calculus along error trajectories** (`matrixBilinearForm`,
   `error_isAC_and_lyapunov_sub`, `two_inner_sub_f1_le`, `sqrt_lyapunov_exp_bound`):
   reusable symmetric bilinear differentiation and eigenvalue-rate exponential decay bounds.
2. **Lipschitz regularity of the uncertainty matching matrix**
   (`observerGain_eq_transpose_of_hasFullRowRank`, `observerGain_lipschitz_of_hasFullRowRank`):
   explicit formula $h(x, u) = ((F P^{-1} F^{\mathrm{T}})^{-1} F f_2(x, u))^{\mathrm{T}}$ and
   state-Lipschitz transfer from $f_2$ to $h$ under full row rank of $F$ (Lemma 2).
3. **Growth-free global observer existence and solution uniqueness**
   (`exists_isLureFullObserverSolFrom_of_plantSol`, `fullOrderObserver_unique_of_isSetMonotone`,
   `fullOrderObserver_unique`, `lurePlant_unique_of_isSetMonotone`, `lurePlant_unique`):
   given any global plant trajectory $x$ on $[t_0, \infty)$, quadratic Lyapunov dissipation of the
   estimation error prevents finite-time escape of $\tilde{x}$, yielding global forward observer
   existence under Assumptions 1–4 without any growth condition on $\mathcal{F}$ or $h$;
   uniqueness of solutions to the full-order observer (Eq. (9)) when $F$ has full row rank
   (Theorem 3(ii)) and of the plant (Eq. (4)) when symmetric $Q > 0$ satisfies $B^{\mathrm{T}} Q
   = C$ (Theorem 3(iii)), including under set-valued monotonicity alone (Remark 3(ii)).
4. **Exponential convergence of the full-order observer** (`fullOrderObserver_exp_bound`,
   `fullOrderObserver_exp_converges_of_isSetMonotone`, `fullOrderObserver_exp_converges`): sharp
   eigenvalue-rate exponential bound and convergence $\tilde{x}(t) - x(t) \to 0$ as $t \to \infty$,
   including under set-valued monotonicity alone (Theorem 4, Remark 3(ii)).
5. **Joint intended-domain non-vacuity witness** (`exists_fullOrderObserver_witness_fin_two`):
   explicit two-dimensional set-valued Lur'e system driven by `ODE.euclideanSetValuedSgn`
   satisfying Assumptions 1–4 and $L_3 \le \beta$ with global plant and observer solutions
   converging from a nonzero initial estimation error.

## Main declarations

- `matrixBilinearForm`, `error_isAC_and_lyapunov_sub`, `two_inner_sub_f1_le`,
  `sqrt_lyapunov_exp_bound`: quadratic Lyapunov error calculus.
- `observerGain_eq_transpose_of_hasFullRowRank`, `observerGain_lipschitz_of_hasFullRowRank`:
  explicit matching-matrix formula and state-Lipschitz transfer (Lemma 2).
- `exists_isLureFullObserverSolFrom_of_plantSol`: growth-free global forward observer existence
  given a global plant solution (Theorem 3(i)).
- `fullOrderObserver_unique_of_isSetMonotone`, `fullOrderObserver_unique`,
  `lurePlant_unique_of_isSetMonotone`, `lurePlant_unique`: uniqueness of full-order observer and
  plant trajectories (Theorem 3(ii)–(iii), Remark 3(ii)).
- `fullOrderObserver_exp_bound`, `fullOrderObserver_exp_converges_of_isSetMonotone`,
  `fullOrderObserver_exp_converges`: sharp exponential error decay and convergence of the
  full-order sliding mode observer (Theorem 4, Remark 3(ii)).
- `exists_fullOrderObserver_witness_fin_two`: joint intended-domain non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`, Section 3):
  - Lemma 2 (lines 396–402): `observerGain_eq_transpose_of_hasFullRowRank`,
    `observerGain_lipschitz_of_hasFullRowRank`.
  - Theorem 3(i)–(iii) (lines 421–475) and Remark 3(ii) (line 637):
    `exists_isLureFullObserverSolFrom_of_plantSol`, `fullOrderObserver_unique_of_isSetMonotone`,
    `fullOrderObserver_unique`, `lurePlant_unique_of_isSetMonotone`, `lurePlant_unique`.
  - Theorem 4 (lines 477–515) and Remark 3(ii) (line 637): `fullOrderObserver_exp_bound`,
    `fullOrderObserver_exp_converges_of_isSetMonotone`, `fullOrderObserver_exp_converges`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set ODE
open scoped Matrix MatrixOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2303_18052

/-! ### 1. Shared Error Dynamics and Lyapunov Decay Helpers -/

section LyapunovHelpers

/-- Continuous bilinear form `(x, y) ↦ ⟪M x, y⟫` induced by a square matrix `M` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixBilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
    (euclideanCLM M)

/-- Definitional unfolding of `matrixBilinearForm`. -/
theorem matrixBilinearForm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixBilinearForm M =
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
        (euclideanCLM M) := by rfl

/-- Pointwise inner-product evaluation of `matrixBilinearForm`. -/
@[simp, grind =]
lemma matrixBilinearForm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matrixBilinearForm M x y = inner ℝ (euclideanCLM M x) y := by rfl

/-- Symmetry of `matrixBilinearForm M` when `M` is a symmetric matrix. -/
lemma matrixBilinearForm_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matrixBilinearForm M x y = matrixBilinearForm M y x := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, inner_euclideanCLM_left,
    hM.eq, real_inner_comm]

/-- Along two Bochner-integral curves `x` and `xTilde` on `[t₀, T]`, the difference
`e = xTilde - x` has density `vxTilde - vx` and quadratic form `t ↦ ⟪M (e t), e t⟫` (for
symmetric `M`) that is absolutely continuous with a.e. derivative `2 ⟪M (ve t), e t⟫`. -/
lemma error_isAC_and_lyapunov_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {vx vxTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hvx : IntervalIntegrable vx volume t₀ T)
    (hrep_x : ∀ t ∈ Set.Icc t₀ T, x t = x t₀ + ∫ s in t₀..t, vx s)
    (hvxT : IntervalIntegrable vxTilde volume t₀ T)
    (hrep_xT : ∀ t ∈ Set.Icc t₀ T, xTilde t = xTilde t₀ + ∫ s in t₀..t, vxTilde s) :
    let e := fun t ↦ xTilde t - x t
    let ve := fun t ↦ vxTilde t - vx t
    IntervalIntegrable ve volume t₀ T ∧
      (∀ t ∈ Set.Icc t₀ T, e t = e t₀ + ∫ s in t₀..t, ve s) ∧
      IsAbsolutelyContinuousOn (fun t ↦ inner ℝ (euclideanCLM M (e t)) (e t)) t₀ T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
        HasDerivAt (fun s ↦ inner ℝ (euclideanCLM M (e s)) (e s))
          (2 * inner ℝ (euclideanCLM M (ve t)) (e t)) t := by
  intro e ve
  have hve : IntervalIntegrable ve volume t₀ T := hvxT.sub hvx
  have hrep_e : ∀ t ∈ Set.Icc t₀ T, e t = e t₀ + ∫ s in t₀..t, ve s := fun t ht ↦ by
    have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ T := by
      rw [uIcc_of_le ht.1, uIcc_of_le ht₀T]; exact Set.Icc_subset_Icc_right ht.2
    have h1 := hvxT.mono_set hsub
    have h2 := hvx.mono_set hsub
    dsimp only [e, ve]
    rw [hrep_xT t ht, hrep_x t ht, intervalIntegral.integral_sub h1 h2]
    abel
  obtain ⟨hAC_half, _⟩ := symm_bilinear_sub_eq_intervalIntegral (matrixBilinearForm M)
    (matrixBilinearForm_symm hM) ht₀T hve hrep_e
  have hAC : IsAbsolutelyContinuousOn (fun t ↦ inner ℝ (euclideanCLM M (e t)) (e t)) t₀ T := by
    obtain ⟨w, hw, hrep_w⟩ := hAC_half
    refine ⟨fun s ↦ 2 * w s, hw.const_mul 2, fun t ht ↦ ?_⟩
    have h := hrep_w t ht
    simp only [matrixBilinearForm_apply] at h
    rw [intervalIntegral.integral_const_mul]
    linarith
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      HasDerivAt (fun s ↦ inner ℝ (euclideanCLM M (e s)) (e s))
        (2 * inner ℝ (euclideanCLM M (ve t)) (e t)) t := by
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T hve hrep_e] with t hdt
    have hp : HasDerivAt (fun s ↦ (matrixBilinearForm M) (e s) (e s))
        ((matrixBilinearForm M) (ve t) (e t) + (matrixBilinearForm M) (e t) (ve t)) t :=
      ((matrixBilinearForm M).hasFDerivAt.comp_hasDerivAt t hdt).clm_apply hdt
    have hp2 : HasDerivAt (fun s ↦ inner ℝ (euclideanCLM M (e s)) (e s))
        (2 * inner ℝ (euclideanCLM M (ve t)) (e t)) t := by
      simpa only [matrixBilinearForm_apply, matrixBilinearForm_symm hM (e t) (ve t), two_mul]
        using hp
    exact hp2
  exact ⟨hve, hrep_e, hAC, hderiv⟩

/-- Cauchy–Schwarz and Young bound
`2 ⟪P (f₁ x̃ u - f₁ x u), x̃ - x⟫ ≤ L₁ (‖x̃ - x‖² + ‖P (x̃ - x)‖²)`
for a symmetric matrix `P` and `L₁`-Lipschitz map `f₁`. -/
lemma two_inner_sub_f1_le {n r : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {L₁ : ℝ} (hf₁ : ∀ x₁ x₂ u, ‖f₁ x₁ u - f₁ x₂ u‖ ≤ L₁ * ‖x₁ - x₂‖)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsSymm)
    (x xTilde : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin r)) :
    2 * inner ℝ (euclideanCLM P (f₁ xTilde u - f₁ x u)) (xTilde - x) ≤
      L₁ * (‖xTilde - x‖ ^ 2 + ‖(euclideanCLM P) (xTilde - x)‖ ^ 2) := by
  have h1 : inner ℝ (euclideanCLM P (f₁ xTilde u - f₁ x u)) (xTilde - x) =
      inner ℝ (f₁ xTilde u - f₁ x u) (euclideanCLM P (xTilde - x)) := by
    rw [inner_euclideanCLM_left, hP.eq]
  have hcs := real_inner_le_norm (f₁ xTilde u - f₁ x u) (euclideanCLM P (xTilde - x))
  have hmul :=
    mul_le_mul_of_nonneg_right (hf₁ xTilde x u) (norm_nonneg (euclideanCLM P (xTilde - x)))
  have h2ab : 2 * (‖xTilde - x‖ * ‖(euclideanCLM P) (xTilde - x)‖) ≤
      ‖xTilde - x‖ ^ 2 + ‖(euclideanCLM P) (xTilde - x)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖xTilde - x‖ - ‖(euclideanCLM P) (xTilde - x)‖)]
  by_cases hn : n = 0
  · subst hn; simp [Subsingleton.elim (xTilde - x) 0]
  · have hpos : 0 < ‖WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) - 0‖ := by
      rw [sub_zero, norm_pos_iff]; intro hz
      have h0c := congrFun (congrArg WithLp.ofLp hz) ⟨0, Nat.pos_of_ne_zero hn⟩
      norm_num at h0c
    have hL₁_nn : 0 ≤ L₁ :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf₁ _ 0 u)) hpos
    rw [h1]; linarith [mul_le_mul_of_nonneg_left h2ab hL₁_nn]

section LyapunovPrivate

variable {n m p r l : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
  {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
  {K : Matrix (Fin m) (Fin p) ℝ}
  {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
  {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
  {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
  {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
  {u : ℝ → EuclideanSpace ℝ (Fin r)} {L₁ L₂ L₃ ε β a b : ℝ}

private lemma two_inner_sgn_sub_f2_le_full (hP : P.PosDef)
    (hPf2 : ∀ z w, (f₂ z w)ᵀ * P = h z w * F)
    (hf₂ : ∀ x₁ x₂ u, ‖euclideanCLM (f₂ x₁ u - f₂ x₂ u)‖ ≤ L₂ * ‖x₁ - x₂‖)
    {θval : EuclideanSpace ℝ (Fin l)} (hθb : ‖θval‖ ≤ L₃)
    (hβ : L₃ ≤ β) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (x xTilde : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin r))
    {η : EuclideanSpace ℝ (Fin p)} (hη : η ∈ unitBallSgn (euclideanCLM F (xTilde - x))) :
    -2 * (β * ‖euclideanCLM (h xTilde u)‖) *
        inner ℝ (euclideanCLM P (euclideanCLM (P⁻¹ * Fᵀ) η)) (xTilde - x) -
      2 * inner ℝ (euclideanCLM P (euclideanCLM (f₂ x u) θval)) (xTilde - x) ≤
      L₂ * L₃ * (‖xTilde - x‖ ^ 2 + ‖(euclideanCLM P) (xTilde - x)‖ ^ 2) := by
  have hP_symm := hP.isHermitian.isSymm
  have hP_mul_inv : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have hterm1 : inner ℝ (euclideanCLM P (euclideanCLM (P⁻¹ * Fᵀ) η)) (xTilde - x) =
      ‖(euclideanCLM F) (xTilde - x)‖ := by
    rw [← euclideanCLM_mul_apply, ← Matrix.mul_assoc, hP_mul_inv, Matrix.one_mul,
      inner_euclideanCLM_left, Matrix.transpose_transpose, real_inner_comm]
    exact inner_of_mem_unitBallSgn hη
  have hsplit : (euclideanCLM (f₂ x u)) θval =
      euclideanCLM (f₂ x u - f₂ xTilde u) θval + euclideanCLM (f₂ xTilde u) θval := by
    rw [euclideanCLM_sub]; simp
  have hterm2a : -inner ℝ (euclideanCLM P (euclideanCLM (f₂ x u - f₂ xTilde u) θval)) (xTilde - x) ≤
      L₂ * L₃ * ‖xTilde - x‖ * ‖(euclideanCLM P) (xTilde - x)‖ := by
    rw [inner_euclideanCLM_left, hP_symm.eq]
    have hnorm : ‖(euclideanCLM (f₂ x u - f₂ xTilde u)) θval‖ ≤ L₂ * L₃ * ‖xTilde - x‖ := by
      have h1 := (euclideanCLM (f₂ x u - f₂ xTilde u)).le_opNorm θval
      have h2 := hf₂ x xTilde u; rw [norm_sub_rev x xTilde] at h2
      linarith [mul_le_mul h2 hθb (norm_nonneg _) (mul_nonneg hL₂ (norm_nonneg _))]
    linarith [neg_le_abs (inner ℝ (euclideanCLM (f₂ x u - f₂ xTilde u) θval)
      (euclideanCLM P (xTilde - x))), abs_real_inner_le_norm
      (euclideanCLM (f₂ x u - f₂ xTilde u) θval) (euclideanCLM P (xTilde - x)),
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg (euclideanCLM P (xTilde - x)))]
  have hterm2b : inner ℝ (euclideanCLM P (euclideanCLM (f₂ xTilde u) θval)) (xTilde - x) =
      inner ℝ θval (euclideanCLM (h xTilde u) (euclideanCLM F (xTilde - x))) := by
    rw [inner_euclideanCLM_left, hP_symm.eq, ← euclideanCLM_mul_apply,
      inner_euclideanCLM_left, ← euclideanCLM_mul_apply, hPf2 xTilde u,
      euclideanCLM_mul_apply]
  have hterm2b_abs : -inner ℝ θval (euclideanCLM (h xTilde u) (euclideanCLM F (xTilde - x))) ≤
      L₃ * ‖euclideanCLM (h xTilde u)‖ * ‖(euclideanCLM F) (xTilde - x)‖ := by
    have hn1 := (euclideanCLM (h xTilde u)).le_opNorm (euclideanCLM F (xTilde - x))
    linarith [neg_le_abs (inner ℝ θval (euclideanCLM (h xTilde u) (euclideanCLM F (xTilde - x)))),
      abs_real_inner_le_norm θval (euclideanCLM (h xTilde u) (euclideanCLM F (xTilde - x))),
      mul_le_mul hθb hn1 (norm_nonneg _) hL₃]
  have hbound : 2 * (L₂ * L₃ * ‖xTilde - x‖ * ‖(euclideanCLM P) (xTilde - x)‖) ≤
      L₂ * L₃ * (‖xTilde - x‖ ^ 2 + ‖(euclideanCLM P) (xTilde - x)‖ ^ 2) := by
    have h2ab : 2 * (‖xTilde - x‖ * ‖(euclideanCLM P) (xTilde - x)‖) ≤
        ‖xTilde - x‖ ^ 2 + ‖(euclideanCLM P) (xTilde - x)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖xTilde - x‖ - ‖(euclideanCLM P) (xTilde - x)‖)]
    linarith [mul_le_mul_of_nonneg_left h2ab (mul_nonneg hL₂ hL₃)]
  have hβ_cancel : -(β * ‖euclideanCLM (h xTilde u)‖ * ‖(euclideanCLM F) (xTilde - x)‖) +
      L₃ * ‖euclideanCLM (h xTilde u)‖ * ‖(euclideanCLM F) (xTilde - x)‖ ≤ 0 := by
    have hnn := mul_nonneg (norm_nonneg (euclideanCLM (h xTilde u)))
      (norm_nonneg (euclideanCLM F (xTilde - x)))
    nlinarith
  rw [hterm1, hsplit, map_add, inner_add_left, hterm2b]; linarith

private lemma lyapunov_deriv_le_on_Icc (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hA4 : IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h)
    (hβ : L₃ ≤ β) (hab : a ≤ b)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsNonautDiffInclusionSolOn (lurePlantField A B C 𝓕 f₁ f₂ u θ) a b x)
    (hxT : IsNonautDiffInclusionSolOn
      (lureFullObserverField A B C F P L K 𝓕 f₁ h β u (lureOutput F x)) a b xTilde) :
    IsAbsolutelyContinuousOn (fun t ↦ inner ℝ (euclideanCLM P (xTilde t - x t)) (xTilde t - x t))
        a b ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        deriv (fun s ↦ inner ℝ (euclideanCLM P (xTilde s - x s)) (xTilde s - x s)) t ≤
          -ε * ‖xTilde t - x t‖ ^ 2 := by
  obtain ⟨_, hL₂_pos, hf₁_lip, hf₂_lip⟩ := isLureLipschitzAssump2_iff.mp hA2
  obtain ⟨hL₃_pos, hθ_bdd⟩ := isLureUncertaintyAssump3_iff.mp hA3
  obtain ⟨_, hP, hLMI, hBTP, hPf2⟩ :=
    isLureObserverLMIAssump4With_iff.mp (isLureObserverLMIAssump4_iff.mp hA4)
  have hP_symm := hP.isHermitian.isSymm
  obtain ⟨vx, hvx, hrep_x, hae_x⟩ := hx
  obtain ⟨vxT, hvxT, hrep_xT, hae_xT⟩ := hxT
  obtain ⟨_, _, hAC, hderiv⟩ := error_isAC_and_lyapunov_sub hP_symm hab hvx hrep_x hvxT hrep_xT
  refine ⟨hAC, ?_⟩
  filter_upwards [hae_x, hae_xT, hderiv] with t htx htxT hdt
  obtain ⟨ω, hω, hvx_eq⟩ := mem_lurePlantField_iff.mp htx
  obtain ⟨ωT, hωT, η, hη, hvxT_eq⟩ := mem_lureFullObserverField_iff.mp htxT
  have hey_eq :
      (euclideanCLM F) (xTilde t) - lureOutput F x t = euclideanCLM F (xTilde t - x t) := by
    rw [lureOutput_apply, map_sub]
  rw [hey_eq] at hωT hη hvxT_eq
  have hve_eq : vxT t - vx t =
      euclideanCLM (A - L * F) (xTilde t - x t) + euclideanCLM B (ωT - ω) +
        (f₁ (xTilde t) (u t) - f₁ (x t) (u t)) -
        (β * ‖(euclideanCLM (h (xTilde t) (u t)))‖) • euclideanCLM (P⁻¹ * Fᵀ) η -
        (euclideanCLM (f₂ (x t) (u t))) (θ t (x t) (u t)) := by
    rw [hvxT_eq, hvx_eq]
    simp only [euclideanCLM_sub, euclideanCLM_mul, sub_apply,
      ContinuousLinearMap.comp_apply, map_sub]; abel
  have hpass := inner_pb_sub_nonpos_of_isSetMonotone hF1 hP_symm hBTP hω hωT
  have hlmi := lmi_quadratic_bound hP_symm hLMI (xTilde t - x t)
  have hf1 := two_inner_sub_f1_le hf₁_lip P hP_symm (x t) (xTilde t) (u t)
  have hf2 := two_inner_sgn_sub_f2_le_full hP hPf2 hf₂_lip (hθ_bdd t (x t) (u t)) hβ
    hL₂_pos.le hL₃_pos.le (x t) (xTilde t) (u t) hη
  rw [hdt.deriv, hve_eq, map_sub, map_sub, map_add, map_add, map_smul, inner_sub_left,
    inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left]
  linarith

end LyapunovPrivate

/-- Exponential norm decay bound from quadratic Lyapunov dissipation `deriv V t ≤ -ε ‖e t‖²`
for `V t = ⟪P (e t), e t⟫` with positive definite `P` on nonempty `Fin n`. -/
lemma sqrt_lyapunov_exp_bound {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {ε t₀ : ℝ} (hε : 0 < ε)
    {e : ℝ → EuclideanSpace ℝ (Fin n)}
    (hV_ac : ∀ T > t₀, IsAbsolutelyContinuousOn (fun t ↦ inner ℝ (euclideanCLM P (e t)) (e t)) t₀ T)
    (hV_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      deriv (fun s ↦ inner ℝ (euclideanCLM P (e s)) (e s)) t ≤ -ε * ‖e t‖ ^ 2) :
    ∀ t ≥ t₀,
      ‖e t‖ ≤ Real.exp (-(ε * (t - t₀)) / (2 * hP.isHermitian.isSymm.maxEigenvalue)) *
        Real.sqrt (inner ℝ (euclideanCLM P (e t₀)) (e t₀) /
          hP.isHermitian.isSymm.minEigenvalue) := by
  have hP_symm := hP.isHermitian.isSymm
  have hmin_pos : 0 < hP_symm.minEigenvalue := hP.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < hP_symm.maxEigenvalue := hP.maxEigenvalue_pos
  let ρ : ℝ := ε / hP_symm.maxEigenvalue
  have hV_exp : ∀ t ≥ t₀,
      inner ℝ (euclideanCLM P (e t)) (e t) ≤
        inner ℝ (euclideanCLM P (e t₀)) (e t₀) * Real.exp (-ρ * (t - t₀)) := by
    refine le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le hV_ac fun T hT ↦ ?_
    filter_upwards [hV_deriv T hT] with t ht
    have hray := inner_le_maxEigenvalue_mul_norm_sq hP_symm (e t)
    have hne : -ε * ‖e t‖ ^ 2 ≤ -ρ * inner ℝ (euclideanCLM P (e t)) (e t) := by
      have hdiv : (ε / hP_symm.maxEigenvalue) * inner ℝ (euclideanCLM P (e t)) (e t) ≤
          (ε / hP_symm.maxEigenvalue) * (hP_symm.maxEigenvalue * ‖e t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hray (by positivity)
      have hsimp : (ε / hP_symm.maxEigenvalue) * (hP_symm.maxEigenvalue * ‖e t‖ ^ 2) =
          ε * ‖e t‖ ^ 2 := by field_simp [hmax_pos.ne']
      dsimp only [ρ]
      linarith
    exact ht.trans hne
  intro t ht
  have hlow := minEigenvalue_mul_norm_sq_le_inner hP_symm (e t)
  have hVt := hV_exp t ht
  have hsq_le : ‖e t‖ ^ 2 ≤
      (inner ℝ (euclideanCLM P (e t₀)) (e t₀) / hP_symm.minEigenvalue) *
        Real.exp (-ρ * (t - t₀)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by
    have hV0 : 0 ≤ inner ℝ (euclideanCLM P (e t₀)) (e t₀) :=
      (mul_nonneg hmin_pos.le (sq_nonneg _)).trans
        (minEigenvalue_mul_norm_sq_le_inner hP_symm (e t₀))
    exact div_nonneg hV0 hmin_pos.le),
    ← Real.exp_half (-ρ * (t - t₀))] at hsqrt
  have hexp : (-ρ * (t - t₀)) / 2 = -(ε * (t - t₀)) / (2 * hP_symm.maxEigenvalue) := by
    dsimp only [ρ]; ring
  rw [hexp] at hsqrt
  linarith

end LyapunovHelpers


/-! ### 2. Growth-Free Observer Existence and Exponential Convergence -/

section Theorem2

private lemma exists_solFrom_of_unit_steps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → Set E} {t₀ : ℝ}
    (hex_unit : ∀ (k : ℕ) (y : E), ∃ σ : ℝ → E,
      σ (t₀ + k) = y ∧ IsNonautDiffInclusionSolOn G (t₀ + k) (t₀ + (k + 1 : ℕ)) σ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ IsNonautDiffInclusionSolFrom G t₀ γ := by
  classical
  let step : ℕ → ℝ → E := Nat.rec (hex_unit 0 x₀).choose fun k prev ↦
    let c := t₀ + (k + 1 : ℕ)
    fun t ↦ if t ≤ c then prev t else (hex_unit (k + 1) (prev c)).choose t
  have hstep_sol (N : ℕ) :
      step N t₀ = x₀ ∧ IsNonautDiffInclusionSolOn G t₀ (t₀ + (N + 1 : ℕ)) (step N) := by
    induction N with
    | zero =>
      refine ⟨?_, ?_⟩
      · change (hex_unit 0 x₀).choose t₀ = x₀
        simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 x₀).choose_spec.1
      · change IsNonautDiffInclusionSolOn G t₀ (t₀ + (0 + 1 : ℕ)) (hex_unit 0 x₀).choose
        simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 x₀).choose_spec.2
    | succ N ih =>
      exact ⟨by dsimp [step]; rw [ite_eq_left (by push_cast; linarith)]; exact ih.1,
        ih.2.concat (by push_cast; linarith) (by push_cast; linarith)
          (hex_unit (N + 1) _).choose_spec.2 (hex_unit (N + 1) _).choose_spec.1⟩
  have hstep_agree {N M : ℕ} (hNM : N ≤ M) :
      ∀ t ≤ t₀ + (N + 1 : ℕ), step M t = step N t := by
    induction hNM with
    | refl => exact fun _ _ ↦ rfl
    | @step m hNm ih =>
      intro t ht; dsimp [step]
      have hle_m : (N + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hNm 1
      rw [ite_eq_left (by push_cast; push_cast at ht; linarith)]; exact ih t ht
  let γ : ℝ → E := fun t ↦ step ⌊max 0 (t - t₀)⌋₊ t
  have hγ_eq (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + N + 1 / 2)) : γ t = step N t := by
    have hlt : max 0 (t - t₀) < (N + 1 : ℕ) :=
      max_lt (by positivity) (by push_cast; linarith [ht.2])
    have hle : ⌊max 0 (t - t₀)⌋₊ ≤ N :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt (le_max_left _ _)).mpr hlt)
    have ht_le : t ≤ t₀ + (⌊max 0 (t - t₀)⌋₊ + 1 : ℕ) := by
      have h1 := Nat.lt_floor_add_one (max 0 (t - t₀))
      push_cast at h1 ⊢; linarith [le_max_right 0 (t - t₀)]
    exact (hstep_agree hle t ht_le).symm
  have hsol_all : ∀ T > t₀, IsNonautDiffInclusionSolOn G t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    obtain ⟨v, hv, hrep, hae⟩ := (hstep_sol N).2.mono le_rfl hT.le (by push_cast; linarith)
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_eq (N + 1) ⟨ht.1, by push_cast; linarith [ht.2]⟩,
        hγ_eq (N + 1) ⟨le_rfl, by push_cast; linarith⟩]
      have h1 := hstep_agree (Nat.le_succ N) t (ht.2.trans (by push_cast; linarith))
      have h2 := hstep_agree (Nat.le_succ N) t₀ (by push_cast; linarith)
      rw [h1, h2]; exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rw [hγ_eq (N + 1) ⟨htmem.1, by push_cast; linarith [htmem.2]⟩,
        hstep_agree (Nat.le_succ N) t (htmem.2.trans (by push_cast; linarith))]
      exact ht
  refine ⟨γ, (hγ_eq 0 ⟨le_rfl, by push_cast; linarith⟩).trans (hstep_sol 0).1,
    fun t ht ↦ ?_, hsol_all⟩
  exact ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
    (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)

section RetractedObserverStep

variable {n m p r l : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
  {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
  {K : Matrix (Fin m) (Fin p) ℝ}
  {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
  {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
  {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
  {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
  {u : ℝ → EuclideanSpace ℝ (Fin r)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
  {L₁ L₂ L₃ ε β t₀ a b : ℝ}

private lemma exists_observer_solOn_retracted [NeZero n]
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hA4 : IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h)
    (hβ : L₃ ≤ β)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hh_cont : Continuous (Function.uncurry h))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (ha : t₀ ≤ a) (hab : a < b) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xT : ℝ → EuclideanSpace ℝ (Fin n), xT a = y₀ ∧
      IsNonautDiffInclusionSolOn
        (lureFullObserverField A B C F P L K 𝓕 f₁ h β u (lureOutput F x)) a b xT := by
  have hx_sol := isLurePlantSolFrom_iff.mp hx
  have hy_cont : ContinuousOn (lureOutput F x) (Set.Ici t₀) :=
    ((euclideanCLM F).continuous.comp_continuousOn hx_sol.1).congr
      fun t _ ↦ lureOutput_apply F x t
  obtain ⟨Mx, hMx_nn, hMx⟩ := continuous_eval_on_compact hx_sol.1 (T := b)
  have hP := hA4.2.1
  have hP_symm := hP.isHermitian.isSymm
  have hmin_pos : 0 < hP_symm.minEigenvalue := hP.isSymm_minEigenvalue_pos
  let V₀ : ℝ := inner ℝ (euclideanCLM P (y₀ - x a)) (y₀ - x a)
  let Re : ℝ := Real.sqrt (V₀ / hP_symm.minEigenvalue) + 1
  let R : ℝ := Mx + Re
  have hR_pos : 0 < R := by dsimp only [R, Re]; positivity
  have herr_of_V : ∀ {e : EuclideanSpace ℝ (Fin n)},
      inner ℝ (euclideanCLM P e) e ≤ V₀ → ‖e‖ ≤ Re - 1 := fun {e} hle ↦ by
    have hlow := minEigenvalue_mul_norm_sq_le_inner hP_symm e
    have hsq : ‖e‖ ^ 2 ≤ V₀ / hP_symm.minEigenvalue := (le_div_iff₀ hmin_pos).mpr (by linarith)
    have hsq' := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg e)] at hsq'; dsimp only [Re]; linarith
  let retr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ (R / max R ‖z‖) • z
  have hretr_eq : ∀ {z}, ‖z‖ ≤ R → retr z = z := fun hz ↦ by
    simp [retr, max_eq_left hz, div_self hR_pos.ne']
  obtain ⟨xT, hxT_a, hxT_sol⟩ := exists_retracted_observer_solOn
    (A := A) (B := B) (C := C) (F := F) (P := P) (L := L) (K := K) (β := β)
    hA1.isMarchaudMap hf₁_cont hh_cont hu_cont hy_cont ha hab hR_pos y₀
  have hxT_cont : ContinuousOn xT (Set.Icc a b) :=
    hxT_sol.isAbsolutelyContinuousOn.continuousOn hab.le
  have hy0_lt_R : ‖y₀‖ < R := by
    have he0 : ‖y₀ - x a‖ ≤ Re - 1 := herr_of_V le_rfl
    have hxa : ‖x a‖ ≤ Mx := hMx a ⟨ha, hab.le⟩
    have htri : ‖y₀‖ ≤ ‖y₀ - x a‖ + ‖x a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y₀ - x a) (x a)
    dsimp only [R]; linarith
  have hstay : ∀ t ∈ Set.Icc a b, ‖xT t‖ ≤ R := by
    by_contra hnot; push Not at hnot
    obtain ⟨t, ht, hgt⟩ := hnot
    obtain ⟨τ, hτ, hτ_gt, hτ_ge, hle_Icc⟩ := exists_first_hit_on_Icc hab.le hxT_cont.norm
      (hxT_a.symm ▸ hy0_lt_R) ⟨t, ht, hgt.le⟩
    have hxT_tau : IsNonautDiffInclusionSolOn
        (lureFullObserverField A B C F P L K 𝓕 f₁ h β u (lureOutput F x)) a τ xT :=
      isNonautDiffInclusionSolOn_of_comp (hxT_sol.mono le_rfl hτ_gt.le hτ.2)
        fun s hs ↦ hretr_eq (hle_Icc s hs)
    have hx_tau : IsNonautDiffInclusionSolOn (lurePlantField A B C 𝓕 f₁ f₂ u θ) a τ x :=
      (hx_sol.2 τ (ha.trans_lt hτ_gt)).mono ha hτ_gt.le le_rfl
    obtain ⟨hV_ac, hV_deriv⟩ :=
      lyapunov_deriv_le_on_Icc hA1.isSetMonotone hA2 hA3 hA4 hβ hτ_gt.le hx_tau hxT_tau
    have hV_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc a τ)),
        deriv (fun r ↦ inner ℝ (euclideanCLM P (xT r - x r)) (xT r - x r)) s ≤ 0 :=
      hV_deriv.mono fun s hs ↦ hs.trans (by nlinarith [hA4.1, sq_nonneg ‖xT s - x s‖])
    have hV_tau_le : inner ℝ (euclideanCLM P (xT τ - x τ)) (xT τ - x τ) ≤ V₀ := by
      have h1 := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hτ_gt.le hV_ac hV_nonpos
      rwa [hxT_a] at h1
    have he_tau : ‖xT τ - x τ‖ ≤ Re - 1 := herr_of_V hV_tau_le
    have hx_tau_le : ‖x τ‖ ≤ Mx := hMx τ ⟨ha.trans hτ.1, hτ.2⟩
    have htri : ‖xT τ‖ ≤ ‖xT τ - x τ‖ + ‖x τ‖ := by
      simpa only [sub_add_cancel] using norm_add_le (xT τ - x τ) (x τ)
    dsimp only [R] at hτ_ge; linarith
  exact ⟨xT, hxT_a, isNonautDiffInclusionSolOn_of_comp hxT_sol fun t ht ↦ hretr_eq (hstay t ht)⟩

end RetractedObserverStep

/-- Growth-free global forward existence on `[t₀, ∞)` for the full-order sliding mode observer:
given any global plant solution `x` from `t₀`, `IsLureFeedbackAssump1 𝓕`, Lipschitz nonlinearities
`f₁, f₂`, bounded uncertainty `θ`, observer LMI gain `(P, L, K, h)` with `L₃ ≤ β`, and continuous
`f₁, h, u`, every initial state `xTilde₀` admits a global observer trajectory driven by `F x`. -/
theorem exists_isLureFullObserverSolFrom_of_plantSol {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {L₁ L₂ L₃ ε β t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hA4 : IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h)
    (hβ : L₃ ≤ β)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hh_cont : Continuous (Function.uncurry h))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (xTilde₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xTilde : ℝ → EuclideanSpace ℝ (Fin n), xTilde t₀ = xTilde₀ ∧
      IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u (lureOutput F x) t₀ xTilde := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ ↦ 0, Subsingleton.elim _ _, isLureFullObserverSolFrom_iff.mpr
      ⟨continuousOn_const, fun T _ ↦ ⟨fun _ ↦ 0, intervalIntegrable_const,
        fun _ _ ↦ by simp, Eventually.of_forall fun t ↦ ?_⟩⟩⟩
    obtain ⟨v, hv⟩ := lureFullObserverField_nonempty (A := A) (B := B) (C := C) (F := F)
      (P := P) (L := L) (K := K) hA1.isMarchaudMap f₁ h β u (lureOutput F x) t 0
    have hv0 : v = 0 := Subsingleton.elim v 0
    rwa [hv0] at hv
  · have : NeZero n := ⟨hn⟩
    obtain ⟨xTilde, hxT0, hxT⟩ := exists_solFrom_of_unit_steps
      (G := lureFullObserverField A B C F P L K 𝓕 f₁ h β u (lureOutput F x)) (t₀ := t₀)
      (fun k y₀ ↦ exists_observer_solOn_retracted hA1 hA2 hA3 hA4 hβ hf₁_cont hh_cont hu_cont hx
        (by linarith) (by push_cast; linarith) y₀) xTilde₀
    exact ⟨xTilde, hxT0, isLureFullObserverSolFrom_iff.mpr hxT⟩

/-- Eigenvalue-rate exponential error bound for the full-order sliding mode observer under
set-valued monotonicity of `𝓕`, Lipschitz nonlinearities `f₁, f₂`, bounded uncertainty `θ`,
full-order LMI gain `(P, L, K, h)` with `γ = L₁ + L₂ L₃`, and `L₃ ≤ β` (`[NeZero n]`). -/
theorem fullOrderObserver_exp_bound {n m p r l : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ ε β t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hA4 : IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h)
    (hβ : L₃ ≤ β)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u (lureOutput F x) t₀ xTilde) :
    let hP := hA4.2.1
    ∀ t ≥ t₀,
      ‖xTilde t - x t‖ ≤
        Real.exp (-(ε * (t - t₀)) / (2 * hP.isHermitian.isSymm.maxEigenvalue)) *
          Real.sqrt (inner ℝ (euclideanCLM P (xTilde t₀ - x t₀)) (xTilde t₀ - x t₀) /
            hP.isHermitian.isSymm.minEigenvalue) := by
  intro hP
  refine sqrt_lyapunov_exp_bound hP hA4.1 (e := fun t ↦ xTilde t - x t)
    (fun T hT ↦ (lyapunov_deriv_le_on_Icc hF1 hA2 hA3 hA4 hβ hT.le
      ((isLurePlantSolFrom_iff.mp hx).2 T hT)
      ((isLureFullObserverSolFrom_iff.mp hxT).2 T hT)).1)
    (fun T hT ↦ (lyapunov_deriv_le_on_Icc hF1 hA2 hA3 hA4 hβ hT.le
      ((isLurePlantSolFrom_iff.mp hx).2 T hT)
      ((isLureFullObserverSolFrom_iff.mp hxT).2 T hT)).2)


/-- Global exponential state convergence of the full-order sliding mode observer assuming only
set-valued monotonicity of `𝓕` (Remark 3(ii)). -/
theorem fullOrderObserver_exp_converges_of_isSetMonotone {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ ε β t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hA4 : IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h)
    (hβ : L₃ ≤ β)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u (lureOutput F x) t₀ xTilde) :
    ∃ C₀ ≥ 0, ∃ rate > 0,
      (∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀))) ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ t, xTilde t - x t = 0 := fun _ ↦ Subsingleton.elim _ 0
    exact ⟨0, le_rfl, 1, zero_lt_one, fun t _ ↦ by simp [hzero t], by simp [hzero]⟩
  · have : NeZero n := ⟨hn⟩
    have hP := hA4.2.1; have hε := hA4.1; have hmax := hP.maxEigenvalue_pos
    let C₀ : ℝ := Real.sqrt (inner ℝ (euclideanCLM P (xTilde t₀ - x t₀)) (xTilde t₀ - x t₀) /
      hP.isHermitian.isSymm.minEigenvalue)
    let rate : ℝ := ε / (2 * hP.isHermitian.isSymm.maxEigenvalue)
    have hbound : ∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀)) := fun t ht ↦ by
      have hb := fullOrderObserver_exp_bound hF1 hA2 hA3 hA4 hβ hx hxT t ht
      have harg : -(ε * (t - t₀)) / (2 * hP.isHermitian.isSymm.maxEigenvalue) = -rate * (t - t₀) :=
        by dsimp only [rate]; ring
      rw [harg] at hb; linarith
    have hexp_lim : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-rate * (t - t₀))) atTop (𝓝 0) := by
      have harg_lim : Tendsto (fun t : ℝ ↦ -rate * (t - t₀)) atTop atBot :=
        (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
          (neg_lt_zero.mpr (by positivity : 0 < rate))
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp harg_lim).const_mul C₀
    exact ⟨C₀, Real.sqrt_nonneg _, rate, by positivity, hbound,
      squeeze_zero_norm' ((eventually_ge_atTop t₀).mono hbound) hexp_lim⟩

/-- Global exponential state convergence of the full-order sliding mode observer: for any
plant trajectory `x` and full-order observer trajectory `xTilde` driven by `y = F x`, the
estimation error `xTilde t - x t` decays exponentially and converges to `0` as `t → ∞`. -/
theorem fullOrderObserver_exp_converges {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {L₁ L₂ L₃ ε β t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hA4 : IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h)
    (hβ : L₃ ≤ β)
    {x xTilde : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ t₀ x)
    (hxT : IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u (lureOutput F x) t₀ xTilde) :
    ∃ C₀ ≥ 0, ∃ rate > 0,
      (∀ t ≥ t₀, ‖xTilde t - x t‖ ≤ C₀ * Real.exp (-rate * (t - t₀))) ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) :=
  fullOrderObserver_exp_converges_of_isSetMonotone hA1.isSetMonotone hA2 hA3 hA4 hβ hx hxT

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the full-order
sliding mode observer: exhibits set-valued `𝓕 = euclideanSetValuedSgn`, full-row-rank `F`,
matrices and nonlinearities satisfying Assumptions 1–4 and `L₃ ≤ β`, and global plant and
observer trajectories `x, xTilde` from `0` with `xTilde 0 ≠ x 0` and
`Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0)`. -/
theorem exists_fullOrderObserver_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (F : Matrix (Fin 1) (Fin 2) ℝ)
      (P : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 1) ℝ)
      (K : Matrix (Fin 1) (Fin 1) ℝ)
      (𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 1) ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (L₁ L₂ L₃ ε β : ℝ)
      (x xTilde : ℝ → EuclideanSpace ℝ (Fin 2)),
      𝓕 = euclideanSetValuedSgn ∧
      F.HasFullRowRank ∧
      IsLureFeedbackAssump1 𝓕 ∧
      IsLureLipschitzAssump2 f₁ f₂ L₁ L₂ ∧
      IsLureUncertaintyAssump3 θ L₃ ∧
      IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h ∧
      L₃ ≤ β ∧
      IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ 0 x ∧
      IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u (lureOutput F x) 0 xTilde ∧
      xTilde 0 ≠ x 0 ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let 𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := euclideanSetValuedSgn
  let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ x
  let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ _ ↦ Matrix.of ![![1], ![0]]
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 1
  let θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let xTilde₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hF : F.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i; fin_cases i
    simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA1 : IsLureFeedbackAssump1 𝓕 := by
    rw [isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap]
    refine ⟨fun x₁ x₂ u₁ u₂ hu₁ hu₂ ↦ ?_, isMarchaudMap_euclideanSetValuedSgn⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    obtain ⟨hu₁_le, _⟩ := mem_setValuedSgn_iff.mp (hu₁ i)
    obtain ⟨hu₂_le, _⟩ := mem_setValuedSgn_iff.mp (hu₂ i)
    have h1 : x₁ i * u₂ i ≤ |x₁ i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hu₂_le (abs_nonneg (x₁ i))).trans_eq (mul_one _))
    have h2 : x₂ i * u₁ i ≤ |x₂ i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hu₁_le (abs_nonneg (x₂ i))).trans_eq (mul_one _))
    change 0 ≤ (u₁ i - u₂ i) * (x₁ i - x₂ i)
    nlinarith
  have hF_bdd : ∃ MF ≥ 0, ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ MF := by
    refine ⟨1, zero_le_one, fun z w hw ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    exact (mem_setValuedSgn_iff.mp (hw 0)).1
  have hA2 : IsLureLipschitzAssump2 f₁ f₂ 1 1 := isLureLipschitzAssump2_iff.mpr
    ⟨zero_lt_one, zero_lt_one, fun _ _ _ ↦ by simp [f₁], fun _ _ _ ↦ by simp [f₂]⟩
  have hA3 : IsLureUncertaintyAssump3 θ 1 :=
    isLureUncertaintyAssump3_iff.mpr ⟨zero_lt_one, fun _ _ _ ↦ by simp [θ]⟩
  have hLMI :
      P * (A - L * F) + (A - L * F)ᵀ * P + (1 + 1 * 1 : ℝ) • P ^ 2 +
        (1 + 1 * 1 : ℝ) • 1 + (1 : ℝ) • 1 ≤ 0 := by
    have hEq :
        P * (A - L * F) + (A - L * F)ᵀ * P + (1 + 1 * 1 : ℝ) • P ^ 2 +
          (1 + 1 * 1 : ℝ) • 1 + (1 : ℝ) • 1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, P, L, F] <;> norm_num
    rw [hEq, Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.PosDef.one.posSemidef
  have hBTP : Bᵀ * P = C - K * F := by
    ext i j; fin_cases i; fin_cases j <;> simp [B, P, C, K, F]
  have hf2P : ∀ z w, (f₂ z w)ᵀ * P = h z w * F := fun _ _ ↦ by
    ext i j; fin_cases i; fin_cases j <;> simp [f₂, P, h, F]
  have hA4 : IsLureObserverLMIAssump4 A B C F f₂ 1 1 1 1 P L K h :=
    ⟨zero_lt_one, Matrix.PosDef.one, hLMI, hBTP, hf2P⟩
  obtain ⟨x, hx0, hx⟩ := exists_isLurePlantSolFrom_of_bdd hA1 hF_bdd continuous_fst continuous_const
    hA2 hA3 continuous_const continuousOn_const x₀
  obtain ⟨xTilde, hxT0, hxT⟩ := exists_isLureFullObserverSolFrom_of_plantSol hA1 hA2 hA3 hA4 le_rfl
    continuous_fst continuous_const continuousOn_const hx xTilde₀
  have hx_ne : xTilde 0 ≠ x 0 := by
    intro heq
    rw [hx0, hxT0] at heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simp [x₀, xTilde₀] at h0
  obtain ⟨_, _, _, _, _, htend⟩ := fullOrderObserver_exp_converges hA1 hA2 hA3 hA4 le_rfl hx hxT
  exact ⟨A, B, C, F, P, L, K, 𝓕, f₁, f₂, h, θ, u, 1, 1, 1, 1, 1, x, xTilde,
    rfl, hF, hA1, hA2, hA3, hA4, le_rfl, hx, hxT, hx_ne, htend⟩

end Theorem2

/-! ### 3. Lipschitz Regularity of `h` and Uniqueness of Observer and Plant Solutions -/

section WellPosednessUniqueness

/-- Explicit formula `h x u = ((F * P⁻¹ * Fᵀ)⁻¹ * F * f₂ x u)ᵀ` for the uncertainty matching
matrix under full row rank of `F`, symmetric positive definite `P`, and `(f₂ x u)ᵀ * P = h x u * F`
(Lemma 2 proof). -/
theorem observerGain_eq_transpose_of_hasFullRowRank {n p r l : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    (hF : F.HasFullRowRank) (hP : P.PosDef)
    (hPf2 : ∀ x u, (f₂ x u)ᵀ * P = h x u * F)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin r)) :
    h x u = ((F * P⁻¹ * Fᵀ)⁻¹ * F * f₂ x u)ᵀ := by
  have hS : (F * P⁻¹ * Fᵀ).PosDef := hF.posDef_mul_inv_mul_transpose hP
  have hP_symm := hP.isHermitian.isSymm
  have hP_mul_inv : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have h1 : f₂ x u = P⁻¹ * Fᵀ * (h x u)ᵀ := by
    have ht := congrArg Matrix.transpose (hPf2 x u)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP_symm.eq] at ht
    calc f₂ x u = (P⁻¹ * P) * f₂ x u := by rw [hP_mul_inv, Matrix.one_mul]
      _ = P⁻¹ * (P * f₂ x u) := Matrix.mul_assoc P⁻¹ P (f₂ x u)
      _ = P⁻¹ * Fᵀ * (h x u)ᵀ := by rw [ht, ← Matrix.mul_assoc]
  have h2 : (F * P⁻¹ * Fᵀ)⁻¹ * F * f₂ x u = (h x u)ᵀ := by
    calc (F * P⁻¹ * Fᵀ)⁻¹ * F * f₂ x u
        = (F * P⁻¹ * Fᵀ)⁻¹ * F * (P⁻¹ * Fᵀ * (h x u)ᵀ) := by rw [h1]
      _ = ((F * P⁻¹ * Fᵀ)⁻¹ * (F * P⁻¹ * Fᵀ)) * (h x u)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ) * (h x u)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ ((F * P⁻¹ * Fᵀ).isUnit_iff_isUnit_det.mp hS.isUnit)]
      _ = (h x u)ᵀ := Matrix.one_mul _
  rw [h2, Matrix.transpose_transpose]

/-- State-Lipschitz regularity of the uncertainty matching matrix `h` (Lemma 2, second claim):
if `F` has full row rank, `P` is symmetric positive definite, `(f₂ x u)ᵀ * P = h x u * F`, and
`f₂` is `L₂`-Lipschitz in `x`, then `h` is Lipschitz in `x` with explicit constant
`‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * L₂`. -/
theorem observerGain_lipschitz_of_hasFullRowRank {n p r l : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {L₂ : ℝ} (hF : F.HasFullRowRank) (hP : P.PosDef)
    (hPf2 : ∀ x u, (f₂ x u)ᵀ * P = h x u * F)
    (hf₂_lip : ∀ x₁ x₂ u, ‖euclideanCLM (f₂ x₁ u - f₂ x₂ u)‖ ≤ L₂ * ‖x₁ - x₂‖) :
    (∀ x₁ x₂ u,
      ‖euclideanCLM (h x₁ u - h x₂ u)‖ ≤
        ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * L₂ * ‖x₁ - x₂‖) ∧
      ∃ L_h > 0, ∀ x₁ x₂ u, ‖euclideanCLM (h x₁ u - h x₂ u)‖ ≤ L_h * ‖x₁ - x₂‖ := by
  have hbound : ∀ x₁ x₂ u,
      ‖euclideanCLM (h x₁ u - h x₂ u)‖ ≤
        ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * L₂ * ‖x₁ - x₂‖ := fun x₁ x₂ u ↦ by
    have hsub : h x₁ u - h x₂ u = ((F * P⁻¹ * Fᵀ)⁻¹ * F * (f₂ x₁ u - f₂ x₂ u))ᵀ := by
      rw [observerGain_eq_transpose_of_hasFullRowRank hF hP hPf2 x₁ u,
        observerGain_eq_transpose_of_hasFullRowRank hF hP hPf2 x₂ u,
        Matrix.mul_sub, Matrix.transpose_sub]
    rw [hsub, norm_transpose_euclideanCLM, euclideanCLM_mul]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * ‖euclideanCLM (f₂ x₁ u - f₂ x₂ u)‖
        ≤ ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * (L₂ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (hf₂_lip x₁ x₂ u) (norm_nonneg _)
      _ = ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * L₂ * ‖x₁ - x₂‖ := by ring
  let L_h : ℝ := ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * max 0 L₂ + 1
  refine ⟨hbound, L_h, by positivity, fun x₁ x₂ u ↦ (hbound x₁ x₂ u).trans ?_⟩
  have hcoef : ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * L₂ ≤ L_h := by
    dsimp only [L_h]
    have h1 : ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * L₂ ≤
        ‖euclideanCLM ((F * P⁻¹ * Fᵀ)⁻¹ * F)‖ * max 0 L₂ :=
      mul_le_mul_of_nonneg_left (le_max_right 0 L₂) (norm_nonneg _)
    linarith
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

/-- **Uniqueness of full-order sliding mode observer solutions under set-valued monotonicity**
(Theorem 3(ii) and Remark 3(ii)): if `𝓕` is monotone, `(f₁, f₂)` satisfies `IsLureLipschitzAssump2`,
`(P, L, K, h)` satisfies `IsLureObserverLMIAssump4With`, `F` has full row rank, and `0 ≤ β`, then
any two global solutions of the full-order observer (Eq. (9)) with the same input `u`, output `y`,
and initial state at `t₀` coincide for all `t ≥ t₀`. -/
theorem fullOrderObserver_unique_of_isSetMonotone {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {L₁ L₂ γ ε β t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA4 : IsLureObserverLMIAssump4With A B C F f₂ γ ε P L K h)
    (hF : F.HasFullRowRank) (hβ : 0 ≤ β)
    {xTilde₁ xTilde₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxT₁ : IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u y t₀ xTilde₁)
    (hxT₂ : IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u y t₀ xTilde₂)
    (hinit : xTilde₁ t₀ = xTilde₂ t₀) :
    ∀ t ≥ t₀, xTilde₁ t = xTilde₂ t := by
  by_cases hn : n = 0
  · subst hn; intro t _; exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    obtain ⟨hL₁_pos, _, hf₁_lip, hf₂_lip⟩ := isLureLipschitzAssump2_iff.mp hA2
    obtain ⟨_, hP, _, hBTP, hPf2⟩ := isLureObserverLMIAssump4With_iff.mp hA4
    have hP_symm := hP.isHermitian.isSymm
    have hP_mul_inv : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
    have hmin_pos : 0 < hP_symm.minEigenvalue := hP.isSymm_minEigenvalue_pos
    obtain ⟨_, L_h, hLh_pos, hh_lip⟩ :=
      observerGain_lipschitz_of_hasFullRowRank hF hP hPf2 hf₂_lip
    let e : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xTilde₁ t - xTilde₂ t
    let V : ℝ → ℝ := fun t ↦ inner ℝ (euclideanCLM P (e t)) (e t)
    let ρ₁ : ℝ := 2 * (‖euclideanCLM (P * (A - L * F))‖ + ‖euclideanCLM P‖ * L₁ +
      β * L_h * ‖euclideanCLM F‖)
    have hρ₁_nn : 0 ≤ ρ₁ := by
      dsimp only [ρ₁]
      have hL₁_nn : 0 ≤ L₁ := hL₁_pos.le
      positivity
    have hV_ac_deriv : (∀ T > t₀, IsAbsolutelyContinuousOn V t₀ T) ∧
        ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
          deriv V t ≤ (ρ₁ / hP_symm.minEigenvalue) * V t := by
      refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
      · obtain ⟨v₁, hv₁, hrep₁, _⟩ := (isLureFullObserverSolFrom_iff.mp hxT₁).2 T hT
        obtain ⟨v₂, hv₂, hrep₂, _⟩ := (isLureFullObserverSolFrom_iff.mp hxT₂).2 T hT
        exact (error_isAC_and_lyapunov_sub hP_symm hT.le hv₂ hrep₂ hv₁ hrep₁).2.2.1
      · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := (isLureFullObserverSolFrom_iff.mp hxT₁).2 T hT
        obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := (isLureFullObserverSolFrom_iff.mp hxT₂).2 T hT
        obtain ⟨_, _, _, hderiv⟩ := error_isAC_and_lyapunov_sub hP_symm hT.le hv₂ hrep₂ hv₁ hrep₁
        filter_upwards [hae₁, hae₂, hderiv] with t ht₁ ht₂ hdt
        obtain ⟨ω₁, hω₁, η₁, hη₁, hv₁_eq⟩ := mem_lureFullObserverField_iff.mp ht₁
        obtain ⟨ω₂, hω₂, η₂, hη₂, hv₂_eq⟩ := mem_lureFullObserverField_iff.mp ht₂
        set ey₁ := euclideanCLM F (xTilde₁ t) - y t
        set ey₂ := euclideanCLM F (xTilde₂ t) - y t
        have hey_sub : ey₁ - ey₂ = euclideanCLM F (e t) := by
          dsimp only [ey₁, ey₂, e]; rw [map_sub]; abel
        have hve_eq : v₁ t - v₂ t =
            euclideanCLM (A - L * F) (e t) + euclideanCLM B (ω₁ - ω₂) +
              (f₁ (xTilde₁ t) (u t) - f₁ (xTilde₂ t) (u t)) -
              β • euclideanCLM (P⁻¹ * Fᵀ)
                (‖euclideanCLM (h (xTilde₁ t) (u t))‖ • η₁ -
                  ‖euclideanCLM (h (xTilde₂ t) (u t))‖ • η₂) := by
          rw [hv₁_eq, hv₂_eq]
          simp only [e, ey₁, ey₂, euclideanCLM_sub, euclideanCLM_mul, sub_apply,
            ContinuousLinearMap.comp_apply, map_sub, map_smul, smul_sub, mul_smul]
          abel
        have htermA : inner ℝ (euclideanCLM P (euclideanCLM (A - L * F) (e t))) (e t) ≤
            ‖euclideanCLM (P * (A - L * F))‖ * ‖e t‖ ^ 2 := by
          rw [← euclideanCLM_mul_apply]
          calc inner ℝ (euclideanCLM (P * (A - L * F)) (e t)) (e t)
              ≤ ‖euclideanCLM (P * (A - L * F)) (e t)‖ * ‖e t‖ := real_inner_le_norm _ _
            _ ≤ (‖euclideanCLM (P * (A - L * F))‖ * ‖e t‖) * ‖e t‖ :=
                mul_le_mul_of_nonneg_right ((euclideanCLM (P * (A - L * F))).le_opNorm (e t))
                  (norm_nonneg _)
            _ = ‖euclideanCLM (P * (A - L * F))‖ * ‖e t‖ ^ 2 := by ring
        have htermB : inner ℝ (euclideanCLM P (euclideanCLM B (ω₁ - ω₂))) (e t) ≤ 0 := by
          have hmono := hF1 (Set.mem_neg.mp hω₁) (Set.mem_neg.mp hω₂)
          have harg : (euclideanCLM C (xTilde₁ t) - euclideanCLM K ey₁) -
              (euclideanCLM C (xTilde₂ t) - euclideanCLM K ey₂) =
              euclideanCLM (Bᵀ * P) (e t) := by
            calc (euclideanCLM C (xTilde₁ t) - euclideanCLM K ey₁) -
                  (euclideanCLM C (xTilde₂ t) - euclideanCLM K ey₂)
                = (euclideanCLM C (xTilde₁ t) - euclideanCLM C (xTilde₂ t)) -
                    (euclideanCLM K ey₁ - euclideanCLM K ey₂) := by abel
              _ = euclideanCLM C (e t) - euclideanCLM K (ey₁ - ey₂) := by
                  rw [← map_sub, ← map_sub]
              _ = euclideanCLM C (e t) - euclideanCLM (K * F) (e t) := by
                  rw [hey_sub, euclideanCLM_mul_apply]
              _ = euclideanCLM (C - K * F) (e t) := by rw [euclideanCLM_sub, sub_apply]
              _ = euclideanCLM (Bᵀ * P) (e t) := by rw [← hBTP]
          have hneg : -ω₁ - -ω₂ = -(ω₁ - ω₂) := by abel
          rw [harg, hneg, inner_neg_right] at hmono
          have htrans : inner ℝ (euclideanCLM P (euclideanCLM B (ω₁ - ω₂))) (e t) =
              inner ℝ (euclideanCLM (Bᵀ * P) (e t)) (ω₁ - ω₂) := by
            rw [← euclideanCLM_mul_apply, inner_euclideanCLM_left, Matrix.transpose_mul,
              hP_symm.eq, real_inner_comm]
          linarith
        have htermf1 :
            inner ℝ (euclideanCLM P (f₁ (xTilde₁ t) (u t) - f₁ (xTilde₂ t) (u t))) (e t) ≤
              ‖euclideanCLM P‖ * L₁ * ‖e t‖ ^ 2 := by
          calc inner ℝ (euclideanCLM P (f₁ (xTilde₁ t) (u t) - f₁ (xTilde₂ t) (u t))) (e t)
              ≤ ‖euclideanCLM P (f₁ (xTilde₁ t) (u t) - f₁ (xTilde₂ t) (u t))‖ * ‖e t‖ :=
                real_inner_le_norm _ _
            _ ≤ (‖euclideanCLM P‖ * ‖f₁ (xTilde₁ t) (u t) - f₁ (xTilde₂ t) (u t)‖) * ‖e t‖ :=
                mul_le_mul_of_nonneg_right ((euclideanCLM P).le_opNorm _) (norm_nonneg _)
            _ ≤ (‖euclideanCLM P‖ * (L₁ * ‖e t‖)) * ‖e t‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hf₁_lip (xTilde₁ t) (xTilde₂ t) (u t))
                    (norm_nonneg _)) (norm_nonneg _)
            _ = ‖euclideanCLM P‖ * L₁ * ‖e t‖ ^ 2 := by ring
        have htermSgn :
            -β * inner ℝ (euclideanCLM P (euclideanCLM (P⁻¹ * Fᵀ)
                (‖euclideanCLM (h (xTilde₁ t) (u t))‖ • η₁ -
                  ‖euclideanCLM (h (xTilde₂ t) (u t))‖ • η₂))) (e t) ≤
              β * L_h * ‖euclideanCLM F‖ * ‖e t‖ ^ 2 := by
          set w : EuclideanSpace ℝ (Fin p) :=
            ‖euclideanCLM (h (xTilde₁ t) (u t))‖ • η₁ - ‖euclideanCLM (h (xTilde₂ t) (u t))‖ • η₂
          have hPF : inner ℝ (euclideanCLM P (euclideanCLM (P⁻¹ * Fᵀ) w)) (e t) =
              inner ℝ (euclideanCLM F (e t)) w := by
            rw [← euclideanCLM_mul_apply, ← Matrix.mul_assoc, hP_mul_inv, Matrix.one_mul,
              inner_euclideanCLM_left, Matrix.transpose_transpose, real_inner_comm]
          have hw_split : w = ‖euclideanCLM (h (xTilde₁ t) (u t))‖ • (η₁ - η₂) +
              (‖euclideanCLM (h (xTilde₁ t) (u t))‖ - ‖euclideanCLM (h (xTilde₂ t) (u t))‖) •
                η₂ := by
            dsimp only [w]; rw [smul_sub, sub_smul]; abel
          have hmono_sgn : 0 ≤ inner ℝ (euclideanCLM F (e t)) (η₁ - η₂) := by
            rw [← hey_sub]; exact isSetMonotone_unitBallSgn hη₁ hη₂
          have hdiff_h : |‖euclideanCLM (h (xTilde₁ t) (u t))‖ -
              ‖euclideanCLM (h (xTilde₂ t) (u t))‖| ≤ L_h * ‖e t‖ := by
            calc |‖euclideanCLM (h (xTilde₁ t) (u t))‖ - ‖euclideanCLM (h (xTilde₂ t) (u t))‖|
                ≤ ‖euclideanCLM (h (xTilde₁ t) (u t)) - euclideanCLM (h (xTilde₂ t) (u t))‖ :=
                  abs_norm_sub_norm_le _ _
              _ = ‖euclideanCLM (h (xTilde₁ t) (u t) - h (xTilde₂ t) (u t))‖ := by
                  rw [euclideanCLM_sub]
              _ ≤ L_h * ‖e t‖ := hh_lip (xTilde₁ t) (xTilde₂ t) (u t)
          have hpart2 : -((‖euclideanCLM (h (xTilde₁ t) (u t))‖ -
                ‖euclideanCLM (h (xTilde₂ t) (u t))‖) * inner ℝ (euclideanCLM F (e t)) η₂) ≤
              L_h * ‖euclideanCLM F‖ * ‖e t‖ ^ 2 := by
            calc -((‖euclideanCLM (h (xTilde₁ t) (u t))‖ -
                    ‖euclideanCLM (h (xTilde₂ t) (u t))‖) * inner ℝ (euclideanCLM F (e t)) η₂)
                ≤ |(‖euclideanCLM (h (xTilde₁ t) (u t))‖ -
                    ‖euclideanCLM (h (xTilde₂ t) (u t))‖) * inner ℝ (euclideanCLM F (e t)) η₂| :=
                  neg_le_abs _
              _ = |‖euclideanCLM (h (xTilde₁ t) (u t))‖ - ‖euclideanCLM (h (xTilde₂ t) (u t))‖| *
                    |inner ℝ (euclideanCLM F (e t)) η₂| := abs_mul _ _
              _ ≤ (L_h * ‖e t‖) * (‖euclideanCLM F (e t)‖ * ‖η₂‖) :=
                  mul_le_mul hdiff_h (abs_real_inner_le_norm _ _) (abs_nonneg _)
                    (mul_nonneg hLh_pos.le (norm_nonneg _))
              _ ≤ (L_h * ‖e t‖) * (‖euclideanCLM F‖ * ‖e t‖ * 1) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul ((euclideanCLM F).le_opNorm (e t))
                      (norm_le_one_of_mem_unitBallSgn hη₂) (norm_nonneg _)
                      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
                    (mul_nonneg hLh_pos.le (norm_nonneg _))
              _ = L_h * ‖euclideanCLM F‖ * ‖e t‖ ^ 2 := by ring
          rw [hPF, hw_split, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hpart1 : 0 ≤ β * (‖euclideanCLM (h (xTilde₁ t) (u t))‖ *
              inner ℝ (euclideanCLM F (e t)) (η₁ - η₂)) :=
            mul_nonneg hβ (mul_nonneg (norm_nonneg _) hmono_sgn)
          have hmul2 := mul_le_mul_of_nonneg_left hpart2 hβ
          linarith
        have hderiv_le : deriv V t ≤ ρ₁ * ‖e t‖ ^ 2 := by
          rw [hdt.deriv, hve_eq, map_sub, map_add, map_add, map_smul, inner_sub_left,
            inner_add_left, inner_add_left, real_inner_smul_left]
          dsimp only [ρ₁]
          linarith
        have hray : ‖e t‖ ^ 2 ≤ V t / hP_symm.minEigenvalue := by
          rw [le_div_iff₀ hmin_pos]
          linarith [minEigenvalue_mul_norm_sq_le_inner hP_symm (e t)]
        calc deriv V t ≤ ρ₁ * ‖e t‖ ^ 2 := hderiv_le
          _ ≤ ρ₁ * (V t / hP_symm.minEigenvalue) := mul_le_mul_of_nonneg_left hray hρ₁_nn
          _ = (ρ₁ / hP_symm.minEigenvalue) * V t := by ring
    have hV_exp : ∀ t ≥ t₀,
        V t ≤ V t₀ * Real.exp (-(-(ρ₁ / hP_symm.minEigenvalue)) * (t - t₀)) :=
      le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le hV_ac_deriv.1 fun T hT ↦ by
        simpa only [neg_neg] using hV_ac_deriv.2 T hT
    intro t ht
    have hVt0 : V t₀ = 0 := by simp [V, e, hinit]
    have hVt_le : V t ≤ 0 := by simpa [hVt0] using hV_exp t ht
    have hlow := minEigenvalue_mul_norm_sq_le_inner hP_symm (e t)
    have hnorm0 : ‖e t‖ = 0 := by
      have hsq0 : ‖e t‖ ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Uniqueness of full-order sliding mode observer solutions** (Theorem 3(ii)): under
Assumptions 1–4 with `L₃ ≤ β` and full row rank of `F`, any two global solutions of Eq. (9) with
the same plant output `y`, control `u`, and initial state at `t₀` coincide for all `t ≥ t₀`. -/
theorem fullOrderObserver_unique {n m p r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {F : Matrix (Fin p) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin p) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin p) ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {L₁ L₂ L₃ ε β t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hA4 : IsLureObserverLMIAssump4 A B C F f₂ L₁ L₂ L₃ ε P L K h)
    (hβ : L₃ ≤ β) (hF : F.HasFullRowRank)
    {xTilde₁ xTilde₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxT₁ : IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u y t₀ xTilde₁)
    (hxT₂ : IsLureFullObserverSolFrom A B C F P L K 𝓕 f₁ h β u y t₀ xTilde₂)
    (hinit : xTilde₁ t₀ = xTilde₂ t₀) :
    ∀ t ≥ t₀, xTilde₁ t = xTilde₂ t :=
  fullOrderObserver_unique_of_isSetMonotone hA1.isSetMonotone hA2 hA4 hF
    ((isLureUncertaintyAssump3_iff.mp hA3).1.le.trans hβ) hxT₁ hxT₂ hinit

/-- **Uniqueness of set-valued Lur'e plant solutions under set-valued monotonicity**
(Theorem 3(iii) and Remark 3(ii)): if `𝓕` is monotone, `(f₁, f₂)` satisfies
`IsLureLipschitzAssump2`, `θ(t)` is bounded by `L₃ > 0`, and there exists a symmetric positive
definite matrix `Q` with `Bᵀ * Q = C`, then any two global solutions of Eq. (4) with the same
initial state at `t₀` coincide for all `t ≥ t₀`. -/
theorem lurePlant_unique_of_isSetMonotone {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {θ : ℝ → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ L₃ t₀ : ℝ}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 (n := n) (r := r) (fun t _ _ ↦ θ t) L₃)
    (hQ : Q.PosDef) (hBTQ : Bᵀ * Q = C)
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u (fun t _ _ ↦ θ t) t₀ x₁)
    (hx₂ : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u (fun t _ _ ↦ θ t) t₀ x₂)
    (hinit : x₁ t₀ = x₂ t₀) :
    ∀ t ≥ t₀, x₁ t = x₂ t := by
  by_cases hn : n = 0
  · subst hn; intro t _; exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    obtain ⟨hL₁_pos, hL₂_pos, hf₁_lip, hf₂_lip⟩ := isLureLipschitzAssump2_iff.mp hA2
    obtain ⟨hL₃_pos, hθ_bdd⟩ := isLureUncertaintyAssump3_iff.mp hA3
    have hQ_symm := hQ.isHermitian.isSymm
    have hmin_pos : 0 < hQ_symm.minEigenvalue := hQ.isSymm_minEigenvalue_pos
    let e : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₁ t - x₂ t
    let V : ℝ → ℝ := fun t ↦ inner ℝ (euclideanCLM Q (e t)) (e t)
    let ρ₂ : ℝ := 2 * (‖euclideanCLM (Q * A)‖ + ‖euclideanCLM Q‖ * (L₁ + L₂ * L₃))
    have hρ₂_nn : 0 ≤ ρ₂ := by dsimp only [ρ₂]; positivity
    have hV_ac_deriv : (∀ T > t₀, IsAbsolutelyContinuousOn V t₀ T) ∧
        ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
          deriv V t ≤ (ρ₂ / hQ_symm.minEigenvalue) * V t := by
      refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
      · obtain ⟨v₁, hv₁, hrep₁, _⟩ := (isLurePlantSolFrom_iff.mp hx₁).2 T hT
        obtain ⟨v₂, hv₂, hrep₂, _⟩ := (isLurePlantSolFrom_iff.mp hx₂).2 T hT
        exact (error_isAC_and_lyapunov_sub hQ_symm hT.le hv₂ hrep₂ hv₁ hrep₁).2.2.1
      · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := (isLurePlantSolFrom_iff.mp hx₁).2 T hT
        obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := (isLurePlantSolFrom_iff.mp hx₂).2 T hT
        obtain ⟨_, _, _, hderiv⟩ := error_isAC_and_lyapunov_sub hQ_symm hT.le hv₂ hrep₂ hv₁ hrep₁
        filter_upwards [hae₁, hae₂, hderiv] with t ht₁ ht₂ hdt
        obtain ⟨ω₁, hω₁, hv₁_eq⟩ := mem_lurePlantField_iff.mp ht₁
        obtain ⟨ω₂, hω₂, hv₂_eq⟩ := mem_lurePlantField_iff.mp ht₂
        have hve_eq : v₁ t - v₂ t =
            euclideanCLM A (e t) + euclideanCLM B (ω₁ - ω₂) +
              (f₁ (x₁ t) (u t) - f₁ (x₂ t) (u t)) +
              euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t)) (θ t) := by
          rw [hv₁_eq, hv₂_eq]
          simp only [e, euclideanCLM_sub, sub_apply, map_sub]
          abel
        have htermA : inner ℝ (euclideanCLM Q (euclideanCLM A (e t))) (e t) ≤
            ‖euclideanCLM (Q * A)‖ * ‖e t‖ ^ 2 := by
          rw [← euclideanCLM_mul_apply]
          calc inner ℝ (euclideanCLM (Q * A) (e t)) (e t)
              ≤ ‖euclideanCLM (Q * A) (e t)‖ * ‖e t‖ := real_inner_le_norm _ _
            _ ≤ (‖euclideanCLM (Q * A)‖ * ‖e t‖) * ‖e t‖ :=
                mul_le_mul_of_nonneg_right ((euclideanCLM (Q * A)).le_opNorm (e t)) (norm_nonneg _)
            _ = ‖euclideanCLM (Q * A)‖ * ‖e t‖ ^ 2 := by ring
        have htermB : inner ℝ (euclideanCLM Q (euclideanCLM B (ω₁ - ω₂))) (e t) ≤ 0 := by
          have hmono := hF1 (Set.mem_neg.mp hω₁) (Set.mem_neg.mp hω₂)
          have harg : euclideanCLM C (x₁ t) - euclideanCLM C (x₂ t) =
              euclideanCLM (Bᵀ * Q) (e t) := by
            rw [← map_sub, hBTQ]
          have hneg : -ω₁ - -ω₂ = -(ω₁ - ω₂) := by abel
          rw [harg, hneg, inner_neg_right] at hmono
          have htrans : inner ℝ (euclideanCLM Q (euclideanCLM B (ω₁ - ω₂))) (e t) =
              inner ℝ (euclideanCLM (Bᵀ * Q) (e t)) (ω₁ - ω₂) := by
            rw [← euclideanCLM_mul_apply, inner_euclideanCLM_left, Matrix.transpose_mul,
              hQ_symm.eq, real_inner_comm]
          linarith
        have htermf1 :
            inner ℝ (euclideanCLM Q (f₁ (x₁ t) (u t) - f₁ (x₂ t) (u t))) (e t) ≤
              ‖euclideanCLM Q‖ * L₁ * ‖e t‖ ^ 2 := by
          calc inner ℝ (euclideanCLM Q (f₁ (x₁ t) (u t) - f₁ (x₂ t) (u t))) (e t)
              ≤ ‖euclideanCLM Q (f₁ (x₁ t) (u t) - f₁ (x₂ t) (u t))‖ * ‖e t‖ :=
                real_inner_le_norm _ _
            _ ≤ (‖euclideanCLM Q‖ * ‖f₁ (x₁ t) (u t) - f₁ (x₂ t) (u t)‖) * ‖e t‖ :=
                mul_le_mul_of_nonneg_right ((euclideanCLM Q).le_opNorm _) (norm_nonneg _)
            _ ≤ (‖euclideanCLM Q‖ * (L₁ * ‖e t‖)) * ‖e t‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hf₁_lip (x₁ t) (x₂ t) (u t)) (norm_nonneg _))
                  (norm_nonneg _)
            _ = ‖euclideanCLM Q‖ * L₁ * ‖e t‖ ^ 2 := by ring
        have htermf2 :
            inner ℝ (euclideanCLM Q
                (euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t)) (θ t))) (e t) ≤
              ‖euclideanCLM Q‖ * (L₂ * L₃) * ‖e t‖ ^ 2 := by
          have hf2_n : ‖euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t)) (θ t)‖ ≤
              L₂ * L₃ * ‖e t‖ := by
            calc ‖euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t)) (θ t)‖
                ≤ ‖euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t))‖ * ‖θ t‖ :=
                  (euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t))).le_opNorm (θ t)
              _ ≤ (L₂ * ‖e t‖) * L₃ :=
                  mul_le_mul (hf₂_lip (x₁ t) (x₂ t) (u t)) (hθ_bdd t 0 0) (norm_nonneg _)
                    (mul_nonneg hL₂_pos.le (norm_nonneg _))
              _ = L₂ * L₃ * ‖e t‖ := by ring
          calc inner ℝ (euclideanCLM Q
                  (euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t)) (θ t))) (e t)
              ≤ ‖euclideanCLM Q (euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t)) (θ t))‖ *
                  ‖e t‖ := real_inner_le_norm _ _
            _ ≤ (‖euclideanCLM Q‖ * ‖euclideanCLM (f₂ (x₁ t) (u t) - f₂ (x₂ t) (u t)) (θ t)‖) *
                  ‖e t‖ :=
                mul_le_mul_of_nonneg_right ((euclideanCLM Q).le_opNorm _) (norm_nonneg _)
            _ ≤ (‖euclideanCLM Q‖ * (L₂ * L₃ * ‖e t‖)) * ‖e t‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hf2_n (norm_nonneg _)) (norm_nonneg _)
            _ = ‖euclideanCLM Q‖ * (L₂ * L₃) * ‖e t‖ ^ 2 := by ring
        have hderiv_le : deriv V t ≤ ρ₂ * ‖e t‖ ^ 2 := by
          rw [hdt.deriv, hve_eq, map_add, map_add, map_add, inner_add_left, inner_add_left,
            inner_add_left]
          dsimp only [ρ₂]
          linarith
        have hray : ‖e t‖ ^ 2 ≤ V t / hQ_symm.minEigenvalue := by
          rw [le_div_iff₀ hmin_pos]
          linarith [minEigenvalue_mul_norm_sq_le_inner hQ_symm (e t)]
        calc deriv V t ≤ ρ₂ * ‖e t‖ ^ 2 := hderiv_le
          _ ≤ ρ₂ * (V t / hQ_symm.minEigenvalue) := mul_le_mul_of_nonneg_left hray hρ₂_nn
          _ = (ρ₂ / hQ_symm.minEigenvalue) * V t := by ring
    have hV_exp : ∀ t ≥ t₀,
        V t ≤ V t₀ * Real.exp (-(-(ρ₂ / hQ_symm.minEigenvalue)) * (t - t₀)) :=
      le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le hV_ac_deriv.1 fun T hT ↦ by
        simpa only [neg_neg] using hV_ac_deriv.2 T hT
    intro t ht
    have hVt0 : V t₀ = 0 := by simp [V, e, hinit]
    have hVt_le : V t ≤ 0 := by simpa [hVt0] using hV_exp t ht
    have hlow := minEigenvalue_mul_norm_sq_le_inner hQ_symm (e t)
    have hnorm0 : ‖e t‖ = 0 := by
      have hsq0 : ‖e t‖ ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Uniqueness of set-valued Lur'e plant solutions** (Theorem 3(iii)): under Assumptions 1–3,
if there exists a symmetric positive definite matrix `Q` satisfying `Bᵀ * Q = C`, then any two
global solutions of Eq. (4) with the same initial state at `t₀` coincide for all `t ≥ t₀`. -/
theorem lurePlant_unique {n m r l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {θ : ℝ → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ L₃ t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA3 : IsLureUncertaintyAssump3 (n := n) (r := r) (fun t _ _ ↦ θ t) L₃)
    (hQ : Q.PosDef) (hBTQ : Bᵀ * Q = C)
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u (fun t _ _ ↦ θ t) t₀ x₁)
    (hx₂ : IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u (fun t _ _ ↦ θ t) t₀ x₂)
    (hinit : x₁ t₀ = x₂ t₀) :
    ∀ t ≥ t₀, x₁ t = x₂ t :=
  lurePlant_unique_of_isSetMonotone hA1.isSetMonotone hA2 hA3 hQ hBTQ hx₁ hx₂ hinit

end WellPosednessUniqueness

end Papers.arxiv_2303_18052
